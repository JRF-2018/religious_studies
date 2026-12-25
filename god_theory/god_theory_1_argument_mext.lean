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

namespace Mext.Argument

/-! argument.mext の原子命題
  1 = k1: #全知^神の記憶モデル [全知]
  2 = f1: 神
  3 = r1: 全知／%法による応報
  4 = f2: 法典が整備され応報が行われている
  5 = v1: 法典が整備され応報が行われている@神がすべてを知っているとすれば説明できる
  6 = c1: 神は全知である〔神〕
  7 = k2: #全能^霊的肉体モデル [全能]
  8 = r2: 全能／%驚異の公共事業
  9 = f3: ピラミッドのような公共事業がなされている
  10 = v2: ピラミッドのような公共事業がなされている@神が何でもなしうるとすれば説明できる
  11 = c2: 神は全能である〔神〕
  12 = k3: #全知全能 [強い全知全能]
  13 = r3: 強い全知全能／$全知
  14 = r4: 強い全知全能／$全能
  15 = x1: （L10 AND/2 #1）
  16 = c3: 神は強い意味で全知全能である〔神〕
  17 = k4: #予知と自由の逆説 [予知の逆説]
  18 = r5: 予知の逆説／%知は事実を含意する
  19 = f4: 知っていることは真である
  20 = r6: 予知の逆説／%実際の世界 w0 で神は知っている
  21 = r7: $全知
  22 = r8: 予知の逆説／%過去の知は、選べる世界のどれでも同じ
  23 = f5: 過去は変えられない
  24 = r9: 予知の逆説／%別様の行いを選べる
  25 = r10: $全能
  26 = x2: （L15 AND/4 #1）
  27 = k5: #石の逆説 [石の逆説]
  28 = r11: 石の逆説／%神はどの石も持ち上げられる
  29 = r12: 石の逆説／%誰にも持ち上げられない石を作れる
  30 = x3: （L22 AND/2 #1）
  31 = k6: #皇帝的全知全能^皇帝的神 [皇帝的]
  32 = q1: 皇帝的／? 人間にとって神が全知全能であるとは、どういうことか
  33 = r13: $予知の逆説
  34 = r14: $石の逆説
  35 = x4: （L29 OR/2 #1）
  36 = r15: 皇帝的／%外れた予想をくつがえし、それを人に悟らせうること
  37 = f6: 予想が違えたとき記録を書き換えられる
  38 = v3: 予想が違えたとき記録を書き換えられる@人間は、くつがえされることで受け容れるしかない
  39 = s1: 皇帝的／? 人間にとって神が全知全能であるとは、どういうことか@答えとして足りる
  40 = c4: 神は人間にとって全知全能である〔神〕
  41 = k7: #上に閉じること^皇帝的神 [上に閉じる]
  42 = r16: 上に閉じる／$強い全知全能
  43 = ab1: ab(強い全知全能)
-/

def T : Mext.Theory where
  W := [2, 4, 9, 19, 23, 37]
  rules := [([5], 3), ([-5], -3), ([-3], -1), ([10], 8), ([-10], -8), ([-8], -7), ([13, 14], 15), ([-13], -15), ([-14], -15), ([-15], -12), ([19], 18), ([-19], -18), ([21], 20), ([-21], -20), ([23], 22), ([-23], -22), ([25], 24), ([-25], -24), ([18, 20, 22, 24], 26), ([-18], -26), ([-20], -26), ([-22], -26), ([-24], -26), ([-26], -17), ([25], 28), ([-25], -28), ([25], 29), ([-25], -29), ([28, 29], 30), ([-28], -30), ([-29], -30), ([-30], -27), ([33], 35), ([34], 35), ([-33, -34], -35), ([38], 36), ([-38], -36), ([35, 36], 32), ([-35], -32), ([-36], -32), ([-32], -31), ([-42], -41), ([1], 13), ([-1], -13), ([7], 14), ([-7], -14), ([1], 21), ([-1], -21), ([7], 25), ([-7], -25), ([17], 33), ([-17], -33), ([27], 34), ([-27], -34), ([12], 42), ([-12], -42)]
  defaults := [
    ⟨[4], [5, 3], [5]⟩,  -- e1
    ⟨[2, 3], [1, 6], [1, 6]⟩,  -- 全知
    ⟨[9], [10, 8], [10]⟩,  -- e2
    ⟨[2, 8], [7, 11], [7, 11]⟩,  -- 全能
    ⟨[2, 15], [12, 16, -43], [12, 16]⟩,  -- 強い全知全能
    ⟨[2, 26], [17, -16], [17, -16, 43]⟩,  -- 予知の逆説
    ⟨[2, 30], [27, -16], [27, -16, 43]⟩,  -- 石の逆説
    ⟨[37], [38, 36], [38]⟩,  -- e3
    ⟨[32], [39], [39]⟩,  -- s1
    ⟨[2, 32], [31, 40], [31, 40]⟩,  -- 皇帝的
    ⟨[2, 42], [41, 40], [41, 40]⟩  -- 上に閉じる
  ]

/-- 優先順位（優先される側, される側。デフォルトの位置） -/
def P : List (Nat × Nat) := [(5, 4), (6, 4)]
/-- その推移的な閉包（Lean が閉じていることを確かめる） -/
def Hi : List (Nat × Nat) := [(5, 4), (6, 4)]

def E1 : List Int := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 30, 36, 37, 38, 40, 41, 42]
/-- E1 の導出の列（証明書） -/
def E1_cert : List Mext.Step := [.rule 10, .rule 14, .dflt 0, .dflt 2, .dflt 7, .rule 0, .rule 3, .rule 35, .dflt 1, .dflt 3, .rule 42, .rule 44, .rule 46, .rule 48, .rule 6, .rule 12, .rule 16, .rule 18, .rule 24, .rule 26, .rule 28, .dflt 4, .rule 54, .dflt 10]
theorem E1_checked : Mext.checkCert T E1 E1_cert = true := by decide +kernel
-- E1 は preferred ではない（Lean では示さない）

def E2 : List Int := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, -16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 43]
/-- E2 の導出の列（証明書） -/
def E2_cert : List Mext.Step := [.rule 10, .rule 14, .dflt 0, .dflt 2, .dflt 7, .rule 0, .rule 3, .rule 35, .dflt 1, .dflt 3, .rule 42, .rule 44, .rule 46, .rule 48, .rule 6, .rule 12, .rule 16, .rule 18, .rule 24, .rule 26, .rule 28, .dflt 5, .dflt 6, .rule 50, .rule 52, .rule 32, .rule 37, .dflt 8, .dflt 9]
theorem E2_checked : Mext.checkCert T E2 E2_cert = true := by decide +kernel
/-- E2 の preferred の証明書（すべての生成デフォルトを、優先の条件を満たす順に） -/
def E2_pcert : List Mext.Step := [.rule 10, .rule 14, .dflt 0, .dflt 2, .dflt 7, .rule 0, .rule 3, .rule 35, .dflt 1, .dflt 3, .rule 42, .rule 44, .rule 46, .rule 48, .rule 6, .rule 12, .rule 16, .rule 18, .rule 24, .rule 26, .rule 28, .dflt 5, .dflt 6, .rule 50, .rule 52, .rule 32, .rule 37, .dflt 8, .dflt 9]
theorem E2_preferred : Mext.checkPref T E2 P Hi E2_pcert = true := by decide +kernel

end Mext.Argument
