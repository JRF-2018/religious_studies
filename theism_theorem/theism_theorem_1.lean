import Mathlib

/-! # 有神論の基本定理 第1冊(theism_theorem_1)

文責: JRF / 執筆: Claude (Anthropic)。MIT License。 -/

namespace TheismTheorem1

open Finset BigOperators

/-! ## 第2章 定理1(集団): 信仰が強まれば、悪は減り、厚生は減らない -/

/-- 一人あたりの厚生。悪をする割合 q、悪の利得 g、悪が他人に与える損 h。 -/
def welfare (q g h : ℝ) : ℝ := q * g - q * h

theorem welfare_eq (q g h : ℝ) : welfare q g h = -q * (h - g) := by
  unfold welfare; ring

/-- 悪の割合が小さいほど、厚生は大きい(悪が負和なら)。 -/
theorem welfare_anti (p q g h : ℝ) (hneg : g < h) (hpq : p ≤ q) :
    welfare q g h ≤ welfare p g h := by
  rw [welfare_eq, welfare_eq]; nlinarith

/-- 定理1。信仰の強い分布 G が弱い分布 F を一次確率優越する(どの値 s でも G s ≤ F s)なら、
    閾値 t = g/R での悪の割合は増えず、悪が負和(g < h)なら厚生は減らない。 -/
theorem thm1 (F G : ℝ → ℝ) (t g h : ℝ) (hfosd : ∀ s, G s ≤ F s) (hneg : g < h) :
    welfare (F t) g h ≤ welfare (G t) g h :=
  welfare_anti _ _ g h hneg (hfosd t)
/-- 定理1(狭義)。閾値をまたぐ人が実際にいれば、厚生は真に増える。 -/
theorem thm1_strict (F G : ℝ → ℝ) (t g h : ℝ) (hlt : G t < F t) (hneg : g < h) :
    welfare (F t) g h < welfare (G t) g h := by
  rw [welfare_eq, welfare_eq]; nlinarith

/-- 個人の損得: 他人から受ける損は自分の行いによらない。自分が悪をすれば g だけ得をする。
    報いは「間接的」で、自分が善であることそのものは自分の得にならない。 -/
theorem indirect (q g h : ℝ) (hg : 0 < g) :
    (-q * h) < (g - q * h) := by linarith
/-! ## 第3章 定理2(集団間): 善の割合と厚生の共分散は非負 -/

/-- 平均。 -/
noncomputable def mean {K : ℕ} (z : Fin K → ℝ) : ℝ := (∑ k, z k) / K

/-- 厚生が善の割合の一次式 W k = c * z k + d なら、共分散(の K 倍)は c × 分散(の K 倍)。 -/
theorem cov_affine {K : ℕ} (z : Fin K → ℝ) (c d : ℝ) :
    ∑ k, ((c * z k + d) - (c * mean z + d)) * (z k - mean z)
      = c * ∑ k, (z k - mean z) ^ 2 := by
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun k _ => ?_); ring

/-- 定理2。W k = -(h - g)(1 - z k) で h > g なら、Cov(W, z) ≥ 0。 -/
theorem thm2 {K : ℕ} (z : Fin K → ℝ) (g h : ℝ) (hneg : g < h) :
    0 ≤ ∑ k, ((-(h - g) * (1 - z k)) - (-(h - g) * (1 - mean z))) * (z k - mean z) := by
  have e : ∀ k, (-(h - g) * (1 - z k)) - (-(h - g) * (1 - mean z))
      = ((h - g) * z k + (-(h - g))) - ((h - g) * mean z + (-(h - g))) := fun k => by ring
  simp_rw [e]; rw [cov_affine]
  exact mul_nonneg (by linarith) (Finset.sum_nonneg (fun k _ => sq_nonneg _))
/-! ## 第4章 定理3(個人): Hamilton 則 -/

/-- 同類と出会う度合い r。善の人の利得から悪の人の利得を引くと r h − g。 -/
theorem hamilton (q g h r : ℝ) :
    (-h * ((1 - r) * q)) - (g - h * (r + (1 - r) * q)) = r * h - g := by ring

theorem hamilton_iff (q g h r : ℝ) :
    (g - h * (r + (1 - r) * q)) < (-h * ((1 - r) * q)) ↔ g < r * h := by
  constructor <;> intro H <;> nlinarith [hamilton q g h r]
/-! ## 第4章 4.3 大集団: ガラスの天井と、規模によらない信仰 -/

/-- ガラスの天井。同類と出会う度合いが N₀/(N₀+N) で薄まるなら、
    善が本人に返るのは N g < N₀ (h − g) の大きさまで。 -/
theorem glass_ceiling (N N0 g h : ℝ) (hN : 0 ≤ N) (hN0 : 0 < N0) :
    g < N0 / (N0 + N) * h ↔ N * g < N0 * (h - g) := by
  have hpos : 0 < N0 + N := by linarith
  rw [div_mul_eq_mul_div, lt_div_iff₀ hpos]
  constructor <;> intro H <;> nlinarith

/-- 規模によらない信仰。β R ≥ g なら、同類と出会う度合い ρ(N) がどう薄まっても、善は損にならない。 -/
theorem scale_free (ρ : ℝ → ℝ) (b R g h : ℝ) (hρ : ∀ N, 0 ≤ ρ N) (hh : 0 ≤ h) (hb : g ≤ b * R) :
    ∀ N, 0 ≤ ρ N * h - g + b * R := by
  intro N; have := mul_nonneg (hρ N) hh; linarith
/-! ## 第5章 信仰の力学: 単調な更新写像の不動点と双安定 -/

/-- 下の罠。単調な T で T a ≤ a なら、a 以下から始めた信仰は、何期たっても a を超えない。 -/
theorem trap_below (T : ℝ → ℝ) (hT : Monotone T) (a x : ℝ) (ha : T a ≤ a) (hx : x ≤ a) :
    ∀ n : ℕ, T^[n] x ≤ a := by
  intro n; induction n with
  | zero => simpa using hx
  | succ n ih => rw [Function.iterate_succ_apply']; exact (hT ih).trans ha

/-- 上の罠。単調な T で b ≤ T b なら、b 以上から始めた信仰は、何期たっても b を割らない。 -/
theorem trap_above (T : ℝ → ℝ) (hT : Monotone T) (b x : ℝ) (hb : b ≤ T b) (hx : b ≤ x) :
    ∀ n : ℕ, b ≤ T^[n] x := by
  intro n; induction n with
  | zero => simpa using hx
  | succ n ih => rw [Function.iterate_succ_apply']; exact hb.trans (hT ih)

/-- 双安定。a < b で T a ≤ a かつ b ≤ T b なら、低い信仰から始めた社会と、高い信仰から始めた
    社会は、同じ規則のもとで、永遠に別の場所にとどまる。 -/
theorem bistable (T : ℝ → ℝ) (hT : Monotone T) (a b x y : ℝ)
    (ha : T a ≤ a) (hb : b ≤ T b) (hx : x ≤ a) (hy : b ≤ y) (hab : a < b) :
    ∀ n : ℕ, T^[n] x < T^[n] y := fun n =>
  lt_of_le_of_lt (trap_below T hT a x ha hx n) (lt_of_lt_of_le hab (trap_above T hT b y hb hy n))
/-- Tarski(Knaster–Tarski)。完備束の上の単調写像には最小と最大の不動点があり、
    どの不動点もそのあいだにある。 -/
theorem tarski {α : Type*} [CompleteLattice α] (T : α →o α) (x : α) (hx : T x = x) :
    T (OrderHom.lfp T) = OrderHom.lfp T ∧ T (OrderHom.gfp T) = OrderHom.gfp T ∧
      OrderHom.lfp T ≤ x ∧ x ≤ OrderHom.gfp T :=
  ⟨T.map_lfp, T.map_gfp, T.lfp_le_fixed hx, T.le_gfp hx.ge⟩
/-! ## 第6章 前提を外すと -/

/-- 狂信の上限。信仰の政治利用 u の得が a u − c u² のとき、頂点 a/(2c) 以上の τ で利用を止めれば、
    それより高い信仰 b をそのまま政治に使うより悪くない。 -/
theorem fanatic_cap (a c τ b : ℝ) (hc : 0 ≤ c) (hτ : a ≤ 2 * c * τ) (hb : τ ≤ b) :
    a * b - c * b ^ 2 ≤ a * τ - c * τ ^ 2 := by
  nlinarith [mul_nonneg hc (mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hb)),
             mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hτ)]
/-- 印としてのタブー。無害な禁止の費用 c を払って、同類と出会う度合いが r から r + ρ に上がり、
    善が本人に返るようになり(g < (r + ρ) h)、c < h − g なら、全員が悪をする社会より厚生が高い。 -/
theorem taboo_signal (r ρ g h c : ℝ) (hafter : g < (r + ρ) * h) (hc : c < h - g) :
    0 < (r + ρ) * h - g ∧ welfare 1 g h < welfare 0 g h - c := by
  unfold welfare; constructor <;> linarith

end TheismTheorem1
