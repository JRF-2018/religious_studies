import Mathlib

/-!
# god_theory_3: 神義論 ―― 悪を許す神の、許せる範囲
文責: JRF / 執筆: Claude (Anthropic)。MIT License。
-/

namespace GodTheory3

/-- 起こる確からしさ e、大きさ H の悪を、自由の値打ち m のために許してよいのは、H ≤ m/e のとき、そのときに限る。 -/
theorem firewall (m e H : ℝ) (he : 0 < e) : 0 ≤ m - e * H ↔ H ≤ m / e := by
  rw [le_div_iff₀ he]; constructor <;> intro h <;> linarith

/-- 悪をなす見込みのある人(割合 q)も創るほうがよいのは、その人の生の値打ち u が、見込まれる悪 e H 以上のとき、そのときに限る。 -/
theorem create_iff (q u e H : ℝ) (hq : 0 < q) :
    (1 - q) * u ≤ (1 - q) * u + q * (u - e * H) ↔ e * H ≤ u := by
  constructor <;> intro h
  · by_contra k; push Not at k; nlinarith [mul_pos hq (sub_pos.mpr k)]
  · nlinarith [mul_nonneg hq.le (sub_nonneg.mpr h)]

/-! ## 第2章 システムとしての悪 -/

/-- 互いに写し合う悪。自分だけの理由 a に、まわりの悪の s 倍が加わるなら、行き着く悪は a/(1 − s) である。 -/
theorem multiplier (a s x : ℝ) (hs : s < 1) : x = a + s * x ↔ x = a / (1 - s) := by
  rw [eq_div_iff (by linarith)]; constructor <;> intro h <;> linarith

/-- 一人のせいである分 1 − s と、一人を裁く効き目 d/(1 − s) の積は、いつも d である。 -/
theorem blame_effect (d s y : ℝ) (hs : s < 1) (hy : y = d / (1 - s)) : (1 - s) * y = d := by
  have : 1 - s ≠ 0 := by linarith
  rw [hy]; field_simp

/-- 裁きの費用 c が見合うのは、悪の写し合い s が 1 − d/c 以上のとき、そのときに限る。 -/
theorem judge_iff (c d s : ℝ) (hc : 0 < c) (hs : s < 1) : c ≤ d / (1 - s) ↔ 1 - d / c ≤ s := by
  rw [le_div_iff₀ (by linarith), sub_le_comm, le_div_iff₀ hc]; constructor <;> intro h <;> linarith

/-! ## 第3章 偽善を善とする -/

/-- 基準 t に届いた人の善だけを t と数えるより、届かない善もそのまま数えるほうが、どの人についても多い(少なくない)。 -/
theorem strict_loses (r : ℝ → ℝ) (t : ℝ) (h1 : ∀ a, t ≤ a → r a = t)
    (h0 : ∀ a, a < t → r a = 0) :
    ∀ a, 0 ≤ a → r a ≤ a := by
  intro a ha
  rcases le_or_gt t a with k | k
  · rw [h1 a k]; exact k
  · rw [h0 a k]; exact ha

/-- しるしが鋭い(a/c が大きい)ほど、値しない人に届く余分は少ない。a q ≤ p c は a/c ≤ p/q のこと。 -/
theorem sharper_signal (a c p q g : ℝ) (ha : c < a) (hp : q < p) (hg : 0 ≤ g)
    (h : a * q ≤ p * c) : q * g / (p - q) ≤ c * g / (a - c) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_nonneg hg (sub_nonneg.mpr h)]

/-- 行いに応じて k 倍を足す助力は、要る報いを 1/(1 + k) に下げる。 -/
theorem matching (g k R : ℝ) (hk : 0 < 1 + k) : 0 ≤ (1 + k) * R - g ↔ g / (1 + k) ≤ R := by
  rw [div_le_iff₀ hk]; constructor <;> intro h <;> linarith

/-! ## 第4章 救われない人 -/

/-- 毎期、率 d で死に、生き残れば率 r で報われる。報われずに死ぬ見込みは d/(1 − (1 − d)(1 − r)) である。 -/
theorem unsaved (d r u : ℝ) (h : 0 < 1 - (1 - d) * (1 - r)) :
    u = d + (1 - d) * ((1 - r) * u) ↔ u = d / (1 - (1 - d) * (1 - r)) := by
  rw [eq_div_iff h.ne']; constructor <;> intro H <;> linarith

/-- 現世の配分 w が何であっても、帳尻 r を合わせる死後の配分 y がある。 -/
theorem afterlife_any : ∀ w r : ℝ, ∃ y, w + y = r := fun w r => ⟨r - w, by ring⟩

/-! ## 第5章 信じさせることと、欺くこと -/

/-- 嘘のない見聞は、信仰の平均を変えない。しるしが見える場合と見えない場合の信仰を、起こる割合で平均すると、もとの s に戻る。 -/
theorem honest_average (s a c : ℝ) (h1 : 0 < s * a + (1 - s) * c) (h0 : 0 < s * (1 - a) + (1 - s) * (1 - c)) :
    (s * a + (1 - s) * c) * (s * a / (s * a + (1 - s) * c))
      + (s * (1 - a) + (1 - s) * (1 - c)) * (s * (1 - a) / (s * (1 - a) + (1 - s) * (1 - c))) = s := by
  rw [mul_div_cancel₀ _ h1.ne', mul_div_cancel₀ _ h0.ne']; ring

/-- だから、嘘なしに、全員の信仰を上げることはできない。 -/
theorem cannot_raise_all (s w x y : ℝ) (h0 : 0 < w) (h1 : w < 1) (h : w * x + (1 - w) * y = s)
    (hx : s ≤ x) (hy : s ≤ y) : x = s ∧ y = s := by
  constructor <;> nlinarith [mul_nonneg h0.le (sub_nonneg.mpr hx), mul_nonneg (sub_pos.mpr h1).le (sub_nonneg.mpr hy)]

/-- 嘘なしに、信仰を t 以上にできる人の割合 w は、s/t までである。 -/
theorem honest_reach (s t w x y : ℝ) (ht : 0 < t) (h0 : 0 ≤ w) (h1 : w ≤ 1) (hx : t ≤ x) (hy : 0 ≤ y)
    (h : w * x + (1 - w) * y = s) : w ≤ s / t := by
  rw [le_div_iff₀ ht]
  nlinarith [mul_nonneg h0 (sub_nonneg.mpr hx), mul_nonneg (sub_nonneg.mpr h1) hy]

end GodTheory3
