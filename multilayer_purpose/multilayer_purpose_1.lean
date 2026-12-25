import Mathlib

/-! # 多層目的: 和と最大値のあいだ -/

namespace MultilayerPurpose

open Finset Real

/-- log-sum-exp(温度 τ)。 -/
noncomputable def lse {n : ℕ} (τ : ℝ) (x : Fin n → ℝ) : ℝ :=
  τ * Real.log (∑ j, Real.exp (x j / τ))

/-- 下界: LSE はどの成分よりも小さくない(最大値以上)。 -/
theorem le_lse {n : ℕ} {τ : ℝ} (hτ : 0 < τ) (x : Fin n → ℝ) (i : Fin n) :
    x i ≤ lse τ x := by
  unfold lse
  have hpos : 0 < Real.exp (x i / τ) := Real.exp_pos _
  have hle : Real.exp (x i / τ) ≤ ∑ j, Real.exp (x j / τ) :=
    Finset.single_le_sum (f := fun j => Real.exp (x j / τ))
      (fun j _ => (Real.exp_pos _).le) (Finset.mem_univ i)
  have hlog : x i / τ ≤ Real.log (∑ j, Real.exp (x j / τ)) := by
    have := Real.log_le_log hpos hle
    rwa [Real.log_exp] at this
  have := mul_le_mul_of_nonneg_left hlog hτ.le
  rwa [mul_div_cancel₀ _ hτ.ne'] at this

/-- 上界: すべての成分が M 以下なら、LSE ≤ M + τ log n。 -/
theorem lse_le {n : ℕ} {τ : ℝ} (hτ : 0 < τ) (hn : 0 < n) (x : Fin n → ℝ) (M : ℝ)
    (hM : ∀ j, x j ≤ M) : lse τ x ≤ M + τ * Real.log n := by
  unfold lse
  have hsum : ∑ j, Real.exp (x j / τ) ≤ (n : ℝ) * Real.exp (M / τ) := by
    calc ∑ j, Real.exp (x j / τ) ≤ ∑ _j : Fin n, Real.exp (M / τ) := by
          apply Finset.sum_le_sum
          intro j _
          apply Real.exp_le_exp.mpr
          exact div_le_div_of_nonneg_right (hM j) hτ.le
      _ = (n : ℝ) * Real.exp (M / τ) := by simp
  have hspos : 0 < ∑ j, Real.exp (x j / τ) := by
    apply Finset.sum_pos (fun j _ => Real.exp_pos _)
    exact ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hlog := Real.log_le_log hspos hsum
  rw [Real.log_mul hnpos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
  have := mul_le_mul_of_nonneg_left hlog hτ.le
  have e : τ * (Real.log n + M / τ) = M + τ * Real.log n := by
    field_simp
    ring
  linarith [this, e.le, e.ge]
/-- 非凸の例: 二つの層で (1,0), (0,1), (9/20, 9/20) の三つの選択肢があるとき、
(9/20, 9/20) はパレート最適だが、重みの和が正なら(負の重みを許しても)、
重み付き和で必ずどちらかの端の選択肢に厳密に負ける。 -/
theorem middle_never_weighted_best (w₁ w₂ : ℝ) (h : 0 < w₁ + w₂) :
    w₁ * (9/20) + w₂ * (9/20) < w₁ * 1 + w₂ * 0 ∨
    w₁ * (9/20) + w₂ * (9/20) < w₁ * 0 + w₂ * 1 := by
  by_contra hc
  rw [not_or, not_lt, not_lt] at hc
  linarith [hc.1, hc.2]
/-- Chebyshev(最大値型)のまとめ方は、弱パレート最適な点すべてに届く。
理想点 u が x* より全層で厳密に上にあるとき、重み λᵢ = 1/(uᵢ − x*ᵢ) を取る。
Chebyshev の値 max_i λᵢ (uᵢ − yᵢ) が 1 未満の選択肢 y があれば、
y は x* を全層で厳密に上回る。x* が弱パレート最適ならそういう y はないので、
x* で Chebyshev の値は最小(= 1)になる。 -/
theorem chebyshev_reaches {k : ℕ} (u xs y : Fin k → ℝ) (hu : ∀ i, xs i < u i)
    (hy : ∀ i, (u i - y i) / (u i - xs i) < 1) : ∀ i, xs i < y i := by
  intro i
  have hp : 0 < u i - xs i := sub_pos.mpr (hu i)
  have := (div_lt_one hp).mp (hy i)
  linarith
/-- x* 自身での Chebyshev の値は、どの層でもちょうど 1。 -/
theorem chebyshev_at_self {k : ℕ} (u xs : Fin k → ℝ) (hu : ∀ i, xs i < u i) (i : Fin k) :
    (u i - xs i) / (u i - xs i) = 1 :=
  div_self (sub_pos.mpr (hu i)).ne'
/-! ## 重み付き和とパレート最適 -/

/-- 選択肢 a が b を(パレートの意味で)支配する: どの層でも悪くなく、どこかで良い。 -/
def Dominates {k : ℕ} (a b : Fin k → ℝ) : Prop :=
  (∀ i, b i ≤ a i) ∧ ∃ i, b i < a i

/-- 正の重みの和を最大にする選択肢は、パレート最適である(誰にも支配されない)。 -/
theorem weighted_max_pareto {k : ℕ} {α : Type*} (f : α → Fin k → ℝ) (w : Fin k → ℝ)
    (hw : ∀ i, 0 < w i) (x : α) (hx : ∀ y, ∑ i, w i * f y i ≤ ∑ i, w i * f x i) :
    ¬ ∃ y, Dominates (f y) (f x) := by
  rintro ⟨y, hle, i, hi⟩
  have hlt : ∑ j, w j * f x j < ∑ j, w j * f y j := by
    apply Finset.sum_lt_sum
    · intro j _
      exact mul_le_mul_of_nonneg_left (hle j) (hw j).le
    · exact ⟨i, Finset.mem_univ _, mul_lt_mul_of_pos_left hi (hw i)⟩
  linarith [hx y]

end MultilayerPurpose
