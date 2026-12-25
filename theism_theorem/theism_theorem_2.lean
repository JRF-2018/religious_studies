import Mathlib

/-! # 有神論の基本定理 第2冊 信仰の維持(theism_theorem_2)

文責: JRF / 執筆: Claude (Anthropic)。MIT License。 -/

namespace TheismTheorem2

open Finset BigOperators

/-! ## 第1章 見聞の帳簿 -/

/-- 見聞の帳簿。良い話の割合 o、良い話の重み A、悪い話の重み C、読み替え率 φ(悪い話のうち、数えない割合)。 -/
def ledger (φ o A C : ℝ) : ℝ := o * A - (1 - φ) * ((1 - o) * C)

/-- 読み替えるほど、同じ現実から、帳簿は信仰に有利になる。 -/
theorem ledger_mono (u v o A C : ℝ) (huv : u ≤ v) (ho : o ≤ 1) (hC : 0 ≤ C) :
    ledger u o A C ≤ ledger v o A C := by
  unfold ledger
  nlinarith [mul_nonneg (sub_nonneg.mpr huv) (mul_nonneg (sub_nonneg.mpr ho) hC)]

/-- すべて読み替えるなら、どんな現実からも、信仰は下がらない。 -/
theorem no_brake (o A C : ℝ) (ho : 0 ≤ o) (hA : 0 ≤ A) : 0 ≤ ledger 1 o A C := by
  unfold ledger; nlinarith [mul_nonneg ho hA]

/-- 比べの定理。更新 U が単調で、いつも T 以上なら、何期たっても U の社会の信仰は T の社会以上。 -/
theorem iterate_dominates (T U : ℝ → ℝ) (hU : Monotone U) (h : ∀ u, T u ≤ U u)
    (x y : ℝ) (hxy : x ≤ y) : ∀ n : ℕ, T^[n] x ≤ U^[n] y := by
  intro n; induction n with
  | zero => simpa using hxy
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (h _).trans (hU ih)
/-- 帳簿が l 以上になるのに要る、良い話の割合。 -/
theorem required (u o l A C : ℝ) (hp : 0 < A + (1 - u) * C) :
    l ≤ ledger u o A C ↔ (l + (1 - u) * C) / (A + (1 - u) * C) ≤ o := by
  unfold ledger; rw [div_le_iff₀ hp]; constructor <;> intro H <;> nlinarith

/-- 読み替えるほど、信仰を保つのに要る「良い現実」は少なくてすむ。 -/
theorem required_anti (u v l A C : ℝ) (huv : u ≤ v) (hv : v ≤ 1) (hA : 0 < A) (hC : 0 < C)
    (hl : l ≤ A) :
    (l + (1 - v) * C) / (A + (1 - v) * C) ≤ (l + (1 - u) * C) / (A + (1 - u) * C) := by
  have h1 : 0 < A + (1 - v) * C := by nlinarith [mul_nonneg (sub_nonneg.mpr hv) hC.le]
  have h2 : 0 < A + (1 - u) * C := by
    nlinarith [mul_nonneg (sub_nonneg.mpr (huv.trans hv)) hC.le]
  rw [div_le_div_iff₀ h1 h2]
  nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr huv) hC.le) (sub_nonneg.mpr hl)]
/-! ## 第2章 占い -/

/-- 占者の評価の期待値。悪い運命を予言する割合 p、助言が守られる割合 q、
    悪い予言・良い予言が実現する割合 rb・rg。当たり外れは助言の守り方と無関係とする。 -/
def teller (p q rb rg : ℝ) : ℝ :=
  p * (q * (1 - rb) + (1 - q) * rb - (1 - q) * (1 - rb) - q * rb)
    + (1 - p) * (q * rg + (1 - q) * (1 - rg) - q * (1 - rg) - (1 - q) * rg)

/-- 神の評価の期待値。悪い予言で、助言が守られたのに実現したときだけ、符号が違う。 -/
def deity (p q rb rg : ℝ) : ℝ :=
  p * (q * (1 - rb) + (1 - q) * rb - (1 - q) * (1 - rb) + q * rb)
    + (1 - p) * (q * rg + (1 - q) * (1 - rg) - q * (1 - rg) - (1 - q) * rg)

/-- 「占いは神に有利」。差はちょうど、特殊な場合の確率の 2 倍。 -/
theorem divination_gap (p q rb rg : ℝ) :
    deity p q rb rg - teller p q rb rg = 2 * (p * q * rb) := by
  unfold deity teller; ring

/-- 占者は五分五分。良い悪いを半々に予言し、実現の割合が同じなら、占者の期待値は 0。 -/
theorem teller_even (q r : ℝ) : teller (1 / 2) q r r = 0 := by unfold teller; ring

/-- 神の評価が負にならない条件。良い悪いを半々に予言し、助言が半分以上守られるなら。 -/
theorem deity_nonneg (q rb rg : ℝ) (h1 : 1 / 2 ≤ q) (h2 : q ≤ 1) (hb : 0 ≤ rb) (hg : 0 ≤ rg) :
    0 ≤ deity (1 / 2) q rb rg := by
  unfold deity
  nlinarith [mul_nonneg (sub_nonneg.mpr h2) hb, mul_nonneg (sub_nonneg.mpr h1) hg]
/-- 正しい帳簿では、見聞のあとの信仰の平均は、見聞の前の信仰に等しい。 -/
theorem bayes_plausible {n : ℕ} (a c : Fin n → ℝ) (p : ℝ)
    (hm : ∀ e, 0 < p * a e + (1 - p) * c e) :
    ∑ e, (p * a e + (1 - p) * c e) * (p * a e / (p * a e + (1 - p) * c e)) = p * ∑ e, a e := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun e _ => mul_div_cancel₀ _ (hm e).ne')

/-- 正しい帳簿の人のうち、信仰が τ 以上になる割合の τ 倍は、信仰の平均を超えない。
    w e は、信仰 b e が τ 以上なら 1、そうでなければ 0 と読む。 -/
theorem persuasion {n : ℕ} (m b w : Fin n → ℝ) (τ : ℝ) (hm : ∀ e, 0 ≤ m e)
    (hw : ∀ e, τ * w e ≤ b e) : 0 ≤ ∑ e, (m e * b e - τ * (m e * w e)) :=
  Finset.sum_nonneg (fun e _ => by nlinarith [mul_nonneg (hm e) (sub_nonneg.mpr (hw e))])
/-! ## 第3章 祈り -/

/-- 願いが叶う割合。自分の努力 e か、他人の善 z の、少なくとも一方が届けば叶う。 -/
def granted (e z : ℝ) : ℝ := 1 - (1 - e) * (1 - z)

/-- 祈りで努力が d 減り、社会の善が w 増えるとき、願いが叶いやすくなるための条件。 -/
theorem prayer_net (e z d w : ℝ) :
    granted e z < granted (e - d) (z + w) ↔ d * (1 - z - w) < w * (1 - e) := by
  unfold granted; constructor <;> intro H <;> nlinarith
/-! ## 第4章 感謝と嫉み -/

/-- 他者の恵みを、割合 w で「良い話」、残りで「悪い話」と読む人の帳簿が、
    社会の恵み o とともに良くなるのは、w が半分を超えるとき、そのときに限る。 -/
theorem envy_slope (w x y : ℝ) (hxy : x < y) :
    w * x + (1 - w) * (1 - x) < w * y + (1 - w) * (1 - y) ↔ 1 / 2 < w := by
  constructor <;> intro H <;> nlinarith

/-- 恵まれた人を見て、そのわけを知らないとき、「誰かの善い行いがあった」見込みは上がる。
    z は善い行いの割合、l は善い行いなしに恵まれる割合。 -/
theorem unseen_good (z l : ℝ) (hz : 0 < z) (hz1 : z < 1) (hl : 0 < l) (hl1 : l < 1) :
    z < z / (z + (1 - z) * l) := by
  have h : 0 < z + (1 - z) * l := by nlinarith [mul_pos (sub_pos.mpr hz1) hl]
  rw [lt_div_iff₀ h]
  nlinarith [mul_pos (mul_pos hz (sub_pos.mpr hz1)) (sub_pos.mpr hl1)]
/-! ## 第5章 タブーと祭り -/

/-- 逃げ場。トーテムの土地では狩らないので、外へ出ていく割合 m だけが減る。
    増える率 r のほうが大きければ、少なくなった資源は必ず増え直す。 -/
theorem refuge_grows (S r m : ℝ) (hS : 0 < S) (h : r * S < r - m) :
    0 < r * S * (1 - S) - m * S := by nlinarith [mul_pos hS (sub_pos.mpr h)]
/-- 祭りごとに証拠 H が入り、次の祭りまでに割合 c だけ残る(1 − c が忘れられる)なら、
    信仰(対数オッズ)は、(1 − c) s = H を満たす s へ、等比で近づく。 -/
theorem festival (T : ℝ → ℝ) (c H s x : ℝ) (hT : ∀ u, T u = c * u + H) (hs : (1 - c) * s = H) :
    ∀ n : ℕ, T^[n] x - s = c ^ n * (x - s) := by
  intro n; induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', hT, pow_succ]
    linear_combination c * ih - hs
/-- 印のタブー。守る人の割合 k に応じて、同類と出会う度合いが r + ρ k に上がる。
    守るのが得になるのは、k が (g/h − r)/ρ を超えるとき、そのときに限る。信仰 β はどこにも出てこない。 -/
theorem sign_threshold (r ρ k g h : ℝ) (hh : 0 < h) (hρ : 0 < ρ) :
    g < (r + ρ * k) * h ↔ (g / h - r) / ρ < k := by
  rw [div_lt_iff₀ hρ, sub_lt_iff_lt_add, div_lt_iff₀ hh]
  constructor <;> intro H <;> nlinarith

end TheismTheorem2
