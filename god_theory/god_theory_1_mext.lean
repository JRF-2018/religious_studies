/-
  MEXT の Extension 検証（mext が自動生成）
  リテラルは整数で表す: 原子 i は i、その否定は -i。
  既定では、mext が書き出した E の導出の列（証明書）を checkCert で確かめる（Γ(E) = E）。
  優先順位があれば、preferred の Extension の証明書を checkPref で確かめる。
  どれも decide +kernel（カーネルでの評価）で検査する。健全性定理は mext の lean/MextSpec.lean にある。
-/
namespace Mext

structure Dflt where
  pre : List Int
  just : List Int
  concl : List Int
deriving Repr

structure Theory where
  W : List Int
  rules : List (List Int × Int)
  defaults : List Dflt

def subsetL (a b : List Int) : Bool := a.all (fun x => b.contains x)

def consistentL (S : List Int) : Bool := S.all (fun x => !S.contains (-x))

/-- E に照らして正当化が無矛盾なデフォルト -/
def okDefaults (T : Theory) (E : List Int) : List Dflt :=
  T.defaults.filter (fun d => d.just.all (fun j => !E.contains (-j)))

/-- 証明書の一段: 規則 i か、デフォルト i を使う -/
inductive Step where
  | rule (i : Nat)
  | dflt (i : Nat)
deriving Repr

/-- 一段を集合 S で使えるなら、加わるリテラルを返す -/
def stepConcl (T : Theory) (E : List Int) (S : List Int) : Step → Option (List Int)
  | .rule i =>
    match T.rules[i]? with
    | some r => if subsetL r.1 S then some [r.2] else none
    | none => none
  | .dflt i =>
    match T.defaults[i]? with
    | some d => if subsetL d.pre S && d.just.all (fun j => !E.contains (-j)) then some d.concl else none
    | none => none

/-- 証明書の各段を順に使い、最後に得られた集合を返す -/
def runCert (T : Theory) (E : List Int) : List Step → List Int → Option (List Int)
  | [], S => some S
  | s :: ss, S =>
    match stepConcl T E S s with
    | some c => runCert T E ss (S ++ c)
    | none => none

/-- E が W を含み、規則と、正当化が E と無矛盾なデフォルトについて閉じている -/
def closedB (T : Theory) (E : List Int) : Bool :=
  subsetL T.W E &&
  T.rules.all (fun r => !subsetL r.1 E || E.contains r.2) &&
  (okDefaults T E).all (fun d => !subsetL d.pre E || subsetL d.concl E)

/-- 証明書による Extension の検査（無矛盾・閉包・導出） -/
def checkCert (T : Theory) (E : List Int) (cert : List Step) : Bool :=
  consistentL E && closedB T E &&
  match runCert T E cert T.W with
  | some S => subsetL E S
  | none => false

/-- 生成デフォルトか（前提が E に含まれ、正当化が E と無矛盾） -/
def genB (E : List Int) (d : Dflt) : Bool :=
  subsetL d.pre E && d.just.all (fun j => !E.contains (-j))

/-- 対立するデフォルトか（前提は E に含まれるが、生成デフォルトではない） -/
def rivalB (E : List Int) (d : Dflt) : Bool :=
  subsetL d.pre E && !(d.just.all (fun j => !E.contains (-j)))

/-- デフォルト i を S で適用するとき、i より優先される対立デフォルトがすべて打ち負かされているか -/
def blockedB (T : Theory) (E : List Int) (hi : List (Nat × Nat)) (S : List Int) (i : Nat) : Bool :=
  hi.all (fun p => p.2 != i ||
    match T.defaults[p.1]? with
    | some da => !rivalB E da || da.just.any (fun j => S.contains (-j))
    | none => true)

/-- 証明書を順に使い、デフォルトの各段で優先の条件を確かめる -/
def runPref (T : Theory) (E : List Int) (hi : List (Nat × Nat)) : List Step → List Int → Bool
  | [], _ => true
  | s :: ss, S =>
    match stepConcl T E S s with
    | some c =>
      (match s with
       | .dflt i => blockedB T E hi S i
       | .rule _ => true) && runPref T E hi ss (S ++ c)
    | none => false

/-- 証明書の中のデフォルトの位置 -/
def dfltIdx : List Step → List Nat
  | [] => []
  | .rule _ :: ss => dfltIdx ss
  | .dflt i :: ss => i :: dfltIdx ss

/-- 優先順位の組が推移的に閉じているか -/
def transClosedB (hi : List (Nat × Nat)) : Bool :=
  hi.all (fun p => hi.all (fun q => p.2 != q.1 || hi.contains (p.1, q.2)))

/-- preferred Extension の検査 -/
def checkPref (T : Theory) (E : List Int) (prio hi : List (Nat × Nat)) (cert : List Step) : Bool :=
  checkCert T E cert && prio.all (fun p => hi.contains p) && transClosedB hi &&
  (List.range T.defaults.length).all (fun i =>
    match T.defaults[i]? with
    | some d => !genB E d || (dfltIdx cert).contains i
    | none => true) &&
  runPref T E hi cert T.W

end Mext

namespace Mext.Omni

/-! omni.mext の原子命題
  1 = k1: #全知^神の記憶モデル [全知]
  2 = f1: 神
  3 = r1: 全知／%法による応報
  4 = f2: 法典が整備され応報が行われている
  5 = c1: 神の未来の行いはすでに定まっている〔神〕
  6 = k2: #全能^霊的肉体モデル [全能]
  7 = r2: 全能／%驚異の公共事業
  8 = f3: ピラミッドのような公共事業がなされている
  9 = k3: #皇帝的全知全能^皇帝的神 [皇帝的]
  10 = r3: 皇帝的／%くつがえす力
  11 = f4: 予想が違えたとき記録を書き換えられる
  12 = c2: 神は全知全能とみなせる〔神〕
-/

def T : Mext.Theory where
  W := [2, 4, 8, 11]
  rules := [([4], 3), ([-4], -3), ([-3], -1), ([8], 7), ([-8], -7), ([-7], -6), ([11], 10), ([-11], -10), ([-10], -9)]
  defaults := [
    ⟨[2, 3], [1, 5], [1, 5]⟩,  -- 全知
    ⟨[2, 7], [6, -5], [6, -5]⟩,  -- 全能
    ⟨[2, 10], [9, 12], [9, 12]⟩  -- 皇帝的
  ]

def E1 : List Int := [1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12]
/-- E1 の導出の列（証明書） -/
def E1_cert : List Mext.Step := [.rule 0, .rule 3, .rule 6, .dflt 0, .dflt 2]
theorem E1_checked : Mext.checkCert T E1 E1_cert = true := by decide +kernel

def E2 : List Int := [2, 3, 4, -5, 6, 7, 8, 9, 10, 11, 12]
/-- E2 の導出の列（証明書） -/
def E2_cert : List Mext.Step := [.rule 0, .rule 3, .rule 6, .dflt 1, .dflt 2]
theorem E2_checked : Mext.checkCert T E2 E2_cert = true := by decide +kernel

end Mext.Omni
