import Mathlib

/-!
# god_theory_6: 三つの神義論
文責: JRF / 執筆: Claude (Anthropic)。MIT License。
-/

namespace GodTheory6

/-! ## 第2章 どれが、いつ崩れるか。A、C は良い話と悪い話の重み、o は良い話の割合、u、v は読み替え率、l は信仰を保つ線 -/

/-- 読み替えるほど、信仰を保つのに要る良い話の割合は、はっきり下がる。 -/
theorem threshold_order (A C l u v : ℝ) (h1 : u < v) (h2 : v ≤ 1) (hA : 0 < A) (hC : 0 < C) (hl : l < A) :
    (l + (1 - v) * C) / (A + (1 - v) * C) < (l + (1 - u) * C) / (A + (1 - u) * C) := by
  have a1 := mul_nonneg (sub_nonneg.2 h2) hC.le
  have a2 := mul_nonneg (sub_nonneg.2 (h1.le.trans h2)) hC.le
  have a3 := mul_pos (mul_pos (sub_pos.2 h1) hC) (sub_pos.2 hl)
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  linarith

/-- 多く読み替える型が崩れる見聞なら、少なく読み替える型は、もう崩れている。 -/
theorem first_fall (A C l o u v : ℝ) (h1 : u ≤ v) (h2 : o ≤ 1) (hC : 0 ≤ C)
    (h : o * A - (1 - v) * ((1 - o) * C) < l) : o * A - (1 - u) * ((1 - o) * C) < l := by
  have := mul_nonneg (sub_nonneg.2 h1) (mul_nonneg (sub_nonneg.2 h2) hC)
  linarith

/-- 悪い話を一件も数えない型は、信仰を保つ線が 0 以下なら、どんな見聞でも崩れない。 -/
theorem never_falls (A C l o v : ℝ) (h1 : 1 ≤ v) (h2 : 0 ≤ o) (h3 : o ≤ 1) (hA : 0 ≤ A) (hC : 0 ≤ C) (hl : l ≤ 0) :
    l ≤ o * A - (1 - v) * ((1 - o) * C) := by
  have a1 := mul_nonneg h2 hA
  have a2 := mul_nonneg (sub_nonneg.2 h1) (mul_nonneg (sub_nonneg.2 h3) hC)
  linarith

/-- 良い話の割合 o のもとで崩れないのは、読み替え率が 1 − (oA − l)/((1 − o)C) 以上のとき、そのときに限る。 -/
theorem slide_iff (A C l o v : ℝ) (h : 0 < (1 - o) * C) :
    l ≤ o * A - (1 - v) * ((1 - o) * C) ↔ 1 - (o * A - l) / ((1 - o) * C) ≤ v := by
  have k : (o * A - l) / ((1 - o) * C) * ((1 - o) * C) = o * A - l := div_mul_cancel₀ _ h.ne'
  constructor <;> intro H
  · by_contra K
    have := mul_pos (sub_pos.2 (not_le.1 K)) h
    linarith
  · have := mul_nonneg (sub_nonneg.2 H) h.le
    linarith

/-! ## 第3章 崩れないことの代金 -/

/-- 良い話の割合が p から q に変わったとき、帳簿は (q − p)(A + (1 − v)C) だけ動く。 -/
theorem sense (A C p q v : ℝ) :
    (q * A - (1 - v) * ((1 - q) * C)) - (p * A - (1 - v) * ((1 - p) * C)) = (q - p) * (A + (1 - v) * C) := by
  ring

/-- 見聞が変わっても帳簿がまったく動かないのは、読み替え率が 1 + A/C のとき、そのときに限る。 -/
theorem silent_iff (A C p q v : ℝ) (hC : 0 < C) (h : p < q) :
    q * A - (1 - v) * ((1 - q) * C) = p * A - (1 - v) * ((1 - p) * C) ↔ v = 1 + A / C := by
  have hq : q - p ≠ 0 := (sub_pos.2 h).ne'
  constructor <;> intro H
  · have k : (q - p) * (A + (1 - v) * C) = 0 := by linarith
    have k2 : A + (1 - v) * C = 0 := (mul_eq_zero.1 k).resolve_left hq
    field_simp
    linarith
  · subst H
    field_simp
    ring

/-- 知らせが鳴る線 m から、崩れる線 l までの幅は、読み替えるほど広い。 -/
theorem margin (A C l m u v : ℝ) (h1 : u < v) (h2 : v ≤ 1) (hA : 0 < A) (hC : 0 < C) (hl : l < m) :
    (m - l) / (A + (1 - u) * C) < (m - l) / (A + (1 - v) * C) := by
  have a1 := mul_nonneg (sub_nonneg.2 h2) hC.le
  have a2 := mul_pos (sub_pos.2 h1) hC
  exact div_lt_div_of_pos_left (sub_pos.2 hl) (by linarith) (by linarith)

/-- 友人の型: 「苦しむ者には罪がある」を認めると、苦しんでいる者には、罪があることになる。 -/
theorem friends_blame (k s : ℕ → ℝ) (h : ∀ i, k i = 1 → s i = 1) (h2 : k 2 = 1) : s 2 = 1 := h 2 h2

/-- もとの応報(罪があれば苦しむ)は、罪のない人が苦しむ世界でも成り立つ。 -/
theorem friends_converse : ∃ s k : ℝ, (s = 1 → k = 1) ∧ k = 1 ∧ ¬ s = 1 := ⟨0, 1, by norm_num⟩

/-! ## 第4章 人が従い続ける条件 -/

/-- 奇跡の率 u と人の手の率 h を合わせた救いが x に届くのは、h が 1 − (1 − x)/(1 − u) 以上のとき、そのときに限る。 -/
theorem hand_enough (h u x : ℝ) (hu : u < 1) : x ≤ 1 - (1 - u) * (1 - h) ↔ 1 - (1 - x) / (1 - u) ≤ h := by
  have hp := sub_pos.2 hu
  have k : (1 - x) / (1 - u) * (1 - u) = 1 - x := div_mul_cancel₀ _ hp.ne'
  constructor <;> intro H
  · by_contra K
    have := mul_pos (sub_pos.2 (not_le.1 K)) hp
    linarith
  · have := mul_nonneg (sub_nonneg.2 H) hp.le
    linarith

/-- 救いが揺れても、信仰の動きがいつも T を下回らず、b ≤ T b なら、b 以上から始めた信仰は b を下回らない。 -/
theorem stay_high (T : ℝ → ℝ) (s : ℕ → ℝ) (b : ℝ) (hT : ∀ u v, u ≤ v → T u ≤ T v) (hb : b ≤ T b) (h0 : b ≤ s 0)
    (hs : ∀ n, T (s n) ≤ s (n + 1)) : ∀ n, b ≤ s n := by
  intro n; induction n with
  | zero => exact h0
  | succ n ih => exact hb.trans ((hT _ _ ih).trans (hs n))

/-- 裏返し: 信仰の動きが T を上回らず、T b ≤ b なら、b 以下に落ちた信仰は b を上回らない。 -/
theorem stay_low (T : ℝ → ℝ) (s : ℕ → ℝ) (b : ℝ) (hT : ∀ u v, u ≤ v → T u ≤ T v) (hb : T b ≤ b) (h0 : s 0 ≤ b)
    (hs : ∀ n, s (n + 1) ≤ T (s n)) : ∀ n, s n ≤ b := by
  intro n; induction n with
  | zero => exact h0
  | succ n ih => exact ((hs n).trans (hT _ _ ih)).trans hb

/-! ## 第5章 二つの支えを一緒に。r はおそれが支える救い、y は引き受ける人の救い -/

/-- おそれが足りない分だけを埋めるとき、救いが r で落ち着くなら k/(k + d) ≤ r、引き受ける人だけの y で落ち着くなら y = k/(k + d)。 -/
theorem two_supports (d k r y : ℝ) (hk : 0 < k) (hd : 0 < d) :
    (y * d = k * (1 - r) ∧ y ≤ r → k / (k + d) ≤ r) ∧ (y * d = k * (1 - y) → y = k / (k + d)) := by
  have hp : 0 < k + d := by linarith
  refine ⟨fun ⟨h1, h2⟩ => ?_, fun h => ?_⟩
  · rw [div_le_iff₀ hp]
    have := mul_le_mul_of_nonneg_right h2 hd.le
    linarith
  · rw [eq_div_iff hp.ne']; linarith

/-- おそれのほうが多く救っているとき、引き受ける人は、一人立ちのときより少ない。 -/
theorem fewer_hands (d k r y : ℝ) (hk : 0 < k) (hd : 0 < d) (h : k / (k + d) < r) (hy : y * d = k * (1 - r)) :
    y < k / (k + d) := by
  have hp : 0 < k + d := by linarith
  have e : k / (k + d) * (k + d) = k := div_mul_cancel₀ _ hp.ne'
  by_contra K
  have a1 := mul_le_mul_of_nonneg_right (not_lt.1 K) hd.le
  have a2 := mul_pos hk (sub_pos.2 h)
  linarith

/-! ## 第6章 前提は、矛盾しない -/

/-- 救いが 0 のとき p の型が崩れ q の型が崩れないなら、q のほうが多く読み替えている。 -/
theorem order_follows (C l p q : ℝ) (hC : 0 < C) (h1 : -(1 - p) * C < l) (h2 : l ≤ -(1 - q) * C) : p < q := by
  by_contra K
  have := mul_nonneg (sub_nonneg.2 (not_lt.1 K)) hC.le
  linarith

/-- 読み替えない型が崩れ、p の型が崩れないなら、p の型は少しは読み替えている。 -/
theorem reads_some (A C l o p : ℝ) (hC : 0 < C) (ho : o < 1) (h1 : o * A - (1 - o) * C < l)
    (h2 : l ≤ o * A - (1 - p) * ((1 - o) * C)) : 0 < p := by
  by_contra K
  have := mul_nonneg (sub_nonneg.2 (not_lt.1 K)) (mul_pos (sub_pos.2 ho) hC).le
  linarith

/-- この冊の話に出てくる数。 -/
structure World where
  (A C l o p q k d r : ℚ)

/-- 前提。番号は、ノートの表の番号から 1 を引いたもの。 -/
def World.prem (W : World) : Fin 11 → Prop
  | 0 => 0 < W.A
  | 1 => 0 < W.C
  | 2 => W.o < 1
  | 3 => W.o * W.A - (1 - W.o) * W.C < W.l
  | 4 => W.l ≤ W.o * W.A - (1 - W.p) * ((1 - W.o) * W.C)
  | 5 => -(1 - W.p) * W.C < W.l
  | 6 => W.l ≤ -(1 - W.q) * W.C
  | 7 => 0 < W.k
  | 8 => 0 < W.d
  | 9 => 0 ≤ W.r
  | 10 => W.d * W.r < W.k * (1 - W.r)

/-- 前提がすべて成り立つ世界。 -/
def ours : World := { A := 1, C := 1, l := -1/10, o := 2/5, p := 1/2, q := 1, k := 1, d := 1, r := 1/4 }

/-- 前提は、矛盾しない。 -/
theorem consistent : ∃ W : World, ∀ i, W.prem i := by
  refine ⟨ours, fun i => ?_⟩
  fin_cases i <;> norm_num [World.prem, ours]

/-- 一つだけを破る世界。 -/
def broken : Fin 11 → World
  | 0 => { ours with A := 0, l := -1/2, p := 2/5 }
  | 1 => { ours with A := 2, C := -1, l := 3/2, p := -1/4, q := -1 }
  | 2 => { ours with o := 2, l := 4, p := -2, q := 5 }
  | 3 => { ours with o := 3/5 }
  | 4 => { ours with p := 0 }
  | 5 => { ours with p := 1 }
  | 6 => { ours with q := 0 }
  | 7 => { ours with k := -1, d := 1/4, r := 2 }
  | 8 => { ours with d := 0 }
  | 9 => { ours with r := -1 }
  | 10 => { ours with r := 3/4 }

/-- どの前提も、残りの十からは出ない。 -/
theorem independent (i : Fin 11) : ∃ W : World, ¬ W.prem i ∧ ∀ j, j ≠ i → W.prem j := by
  refine ⟨broken i, ?_, fun j hj => ?_⟩
  · fin_cases i <;> norm_num [World.prem, broken, ours]
  · fin_cases i <;> fin_cases j <;> first | exact absurd rfl hj | norm_num [World.prem, broken, ours]

end GodTheory6
