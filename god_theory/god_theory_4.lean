import Mathlib

/-!
# god_theory_4: 極限状態と、モジュールの数
文責: JRF / 執筆: Claude (Anthropic)。MIT License。
-/

namespace GodTheory4

/-- 落とし穴。善い人の割合が u のとき、次の期に u を超えないなら、u 以下から始めた社会は u を超えられない。 -/
theorem trap (f : ℝ → ℝ) (S x u z : ℝ) (hf : ∀ a b, a ≤ b → f a ≤ f b) (hS : 0 ≤ S)
    (hu : f (S * u + x) ≤ u) (hz : z ≤ u) : f (S * z + x) ≤ u := by
  have h1 : S * z ≤ S * u := mul_le_mul_of_nonneg_left hz hS
  exact le_trans (hf _ _ (by linarith)) hu

/-- 割合 u のところで止まらずに増えるのは、下限の力 x が g − S u を超えるとき、そのときに限る(g は、割合 u の人が善を行うのに要る罰の見込み)。 -/
theorem floor_iff (f : ℝ → ℝ) (S x u g : ℝ) (hf : ∀ a b, a < b ↔ f a < f b) (hg : f g = u) :
    u < f (S * u + x) ↔ g - S * u < x := by
  have h := hf g (S * u + x)
  rw [hg] at h
  rw [← h]; constructor <;> intro k <;> linarith

/-- 善い割合 z の n 人に、まだ善を行わない m 人が加わっても、割合が u 以上に保たれるのは、m ≤ n(z − u)/u のとき、そのときに限る。 -/
theorem newcomers (n m z u : ℝ) (hu : 0 < u) (hn : 0 < n) (hm : 0 ≤ m) :
    u ≤ n * z / (n + m) ↔ m ≤ n * (z - u) / u := by
  have h : 0 < n + m := by linarith
  rw [le_div_iff₀ h, le_div_iff₀ hu]; constructor <;> intro k <;> nlinarith

/-- 毎期 v の割合で人が加わっても、薄まったあとの割合 y で (1 + v) y 以上の善が戻るなら、その水準は保たれ続ける。 -/
theorem growth_holds (f : ℝ → ℝ) (S x v y z : ℝ) (hf : ∀ a b, a ≤ b → f a ≤ f b) (hS : 0 ≤ S)
    (hy : (1 + v) * y ≤ f (S * y + x)) (hz : y ≤ z) : (1 + v) * y ≤ f (S * z + x) := by
  have h1 : S * y ≤ S * z := mul_le_mul_of_nonneg_left hz hS
  exact le_trans hy (hf _ _ (by linarith))

/-- 一つの構えに三つの必要を混ぜると、凸の善(二乗)では、一つに集中したときの 1 を超えない。 -/
theorem split_beats_mix (k p q : ℝ) (hk : 0 ≤ k) (hp : 0 ≤ p) (hq : 0 ≤ q) (h : k + p + q = 1) :
    k * k + p * p + q * q ≤ 1 := by
  have e : (k + p + q) * (k + p + q) = 1 := by rw [h]; ring
  nlinarith [mul_nonneg hk hp, mul_nonneg hp hq, mul_nonneg hk hq]

/-- 一人あたり w の値打ちを持つまとまりが、維持費 c に見合うのは、人数 N が c/w 以上のとき、そのときに限る。 -/
theorem module_size (w c N : ℝ) (hw : 0 < w) : c ≤ w * N ↔ c / w ≤ N := by
  rw [div_le_iff₀ hw]; constructor <;> intro h <;> linarith

end GodTheory4
