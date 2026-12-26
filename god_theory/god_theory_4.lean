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

/-! ## 第5章 四冊を、一つの社会に -/

/-- 一つの世界を決める数。記号はノートの表のとおり(n は奇跡の率)。 -/
structure World where
  (g h m z k p q S x y R a b n s d L f w C N : ℚ)

/-- 数の範囲。 -/
def World.range (W : World) : Prop :=
  0 < W.g ∧ 0 < W.h ∧ 0 ≤ W.m ∧ 0 ≤ W.z ∧ W.z ≤ 1 ∧ 0 ≤ W.k ∧ 0 ≤ W.p ∧ 0 ≤ W.q ∧ 0 ≤ W.S ∧ 0 ≤ W.x ∧
  0 ≤ W.y ∧ W.y ≤ 1 ∧ 0 ≤ W.R ∧ 0 ≤ W.a ∧ W.a ≤ 1 ∧ 0 ≤ W.b ∧ W.b ≤ 1 ∧ 0 ≤ W.n ∧ W.n ≤ 1 ∧ 0 ≤ W.s ∧ W.s ≤ 1 ∧
  0 < W.d ∧ W.d ≤ 1 ∧ 0 < W.L ∧ 0 < W.f ∧ 0 < W.w ∧ 0 < W.C ∧ 0 < W.N

/-- 四冊の前提。番号はノートの表の番号から 1 を引いたもの。 -/
def World.prem (W : World) : Fin 15 → Prop
  | 0 => W.k + W.p + W.q ≤ 1
  | 1 => 0 < W.k
  | 2 => 0 < W.q
  | 3 => W.g < W.h
  | 4 => W.z < 1
  | 5 => (1 - W.z) * W.h ≤ W.m
  | 6 => W.g ≤ W.R * (W.a - W.b)
  | 7 => 0 < W.b
  | 8 => 0 < W.n
  | 9 => W.f ≤ W.d * ((1 - W.s * W.n) * W.L)
  | 10 => 1 ≤ W.s
  | 11 => W.S * W.y < W.g
  | 12 => W.g - W.S * W.y < W.x
  | 13 => W.x ≤ W.p
  | 14 => W.C ≤ W.w * W.N

/-- 前提がすべて成り立つ世界。 -/
def town : World :=
  { g := 1/4, h := 1, m := 1, z := 9/10, k := 1/2, p := 1/4, q := 1/4, S := 1, x := 1/5, y := 1/10, R := 1,
    a := 4/5, b := 3/10, n := 1/20, s := 1, d := 1/10, L := 10, f := 1/2, w := 3/10, C := 10, N := 100 }

/-- 四冊の前提は、矛盾しない。 -/
theorem consistent : ∃ W : World, W.range ∧ ∀ i, W.prem i := by
  refine ⟨town, by norm_num [World.range, town], fun i => ?_⟩
  fin_cases i <;> norm_num [World.prem, town]

/-- 一つだけを破る世界。 -/
def broken : Fin 15 → World
  | 0 => { town with k := 1 }
  | 1 => { town with k := 0 }
  | 2 => { town with q := 0 }
  | 3 => { town with h := 1/4 }
  | 4 => { town with z := 1 }
  | 5 => { town with m := 0 }
  | 6 => { town with R := 0 }
  | 7 => { town with b := 0 }
  | 8 => { town with n := 0 }
  | 9 => { town with f := 2 }
  | 10 => { town with s := 1/2 }
  | 11 => { town with S := 3 }
  | 12 => { town with x := 1/10 }
  | 13 => { town with p := 1/10 }
  | 14 => { town with N := 10 }

/-- どの前提も、残りの十四からは出ない。 -/
theorem independent (i : Fin 15) : ∃ W : World, W.range ∧ ¬ W.prem i ∧ ∀ j, j ≠ i → W.prem j := by
  refine ⟨broken i, ?_, ?_, fun j hj => ?_⟩
  · fin_cases i <;> norm_num [World.range, broken, town]
  · fin_cases i <;> norm_num [World.prem, broken, town]
  · fin_cases i <;> fin_cases j <;> first | exact absurd rfl hj | norm_num [World.prem, broken, town]

/-- 第3冊の上限を守る世界は、第2冊の「作り込む理由」の条件も満たす。 -/
theorem limit_gives_design (g h m z : ℝ) (hg : 0 < g) (hz : z < 1) (h1 : (1 - z) * h ≤ m) :
    (1 - z) * (h - g) ≤ m := by
  nlinarith [mul_pos (sub_pos.mpr hz) hg]

/-- 人が備え、しかも欺かれていないなら、必ず救う神ではありえない。 -/
theorem honest_leaves (d f L n s : ℝ) (hd : 0 < d) (hL : 0 < L) (hf : 0 < f)
    (h : f ≤ d * ((1 - s * n) * L)) (hs : s = 1) : n < 1 := by
  subst hs
  by_contra H
  have h1 : 0 ≤ (n - 1) * (d * L) := mul_nonneg (by linarith) (mul_pos hd hL).le
  nlinarith

/-- 何もないところから始める世界では、くつがえす力は 0 でも 1 でもない。 -/
theorem power_between (g k p q S x y : ℝ) (h1 : k + p + q ≤ 1) (hk : 0 < k) (hq : 0 < q)
    (h2 : S * y < g) (h3 : g - S * y < x) (h4 : x ≤ p) : 0 < p ∧ p < 1 := by
  constructor <;> linarith

end GodTheory4
