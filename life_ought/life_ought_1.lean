import Mathlib

/-!
# life_ought_1: 「生きたい」から「べき」へ
文責: JRF / 執筆: Claude (Anthropic)。MIT License。
-/

namespace LifeOught1

/-! ## 第1章 続きやすいものが残る。p は続きやすい型の割合、w と v は二つの型の続きやすさ -/

/-- 続きやすさの平均は、どの型も変わらないのに、下がることがない。 -/
theorem mean_up (p v w : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    (p * w + (1 - p) * v) ^ 2 ≤ p * w ^ 2 + (1 - p) * v ^ 2 := by
  have := mul_nonneg (mul_nonneg h0 (sub_nonneg.2 h1)) (sq_nonneg (w - v))
  linarith

/-- 一期ごとに 1 + d 倍になる比は、少なくとも期の数に比例して大きくなる。 -/
theorem odds_grow (c d : ℝ) (r : ℕ → ℝ) (hc : 0 ≤ c) (hd : 0 ≤ d) (h0 : r 0 = c) (hr : ∀ n, r (n + 1) = (1 + d) * r n) :
    ∀ n : ℕ, c * (1 + n * d) ≤ r n := by
  intro n; induction n with
  | zero => rw [h0]; simp
  | succ n ih =>
    rw [hr]; push_cast
    have a1 := mul_nonneg (by linarith : 0 ≤ 1 + d) (sub_nonneg.2 ih)
    have a2 : 0 ≤ c * ((n : ℝ) * (d * d)) := by positivity
    linarith

/-- 長く続いたものほど多くの残骸を残すなら、残骸の中で増えるのは長く続く型で、そのときに限る。 -/
theorem residue_iff (p v w : ℝ) (h0 : 0 < p) (h1 : p < 1) (hv : 0 < v) (hw : 0 < w) :
    p < p * w / (p * w + (1 - p) * v) ↔ v < w := by
  have hq := sub_pos.2 h1
  rw [lt_div_iff₀ (by positivity)]
  constructor <;> intro h
  · by_contra K
    have := mul_nonneg (mul_pos h0 hq).le (sub_nonneg.2 (not_lt.1 K))
    linarith
  · have := mul_pos (mul_pos h0 hq) (sub_pos.2 h)
    linarith

/-! ## 第2章 一つの式。u n は「n 回目まで、まだ起きていない」見込み -/

/-- 毎回 p 以上の割合で減るものは、n 回のあとには 1/(1 + n p) 以下になる。 -/
theorem wears_out (p : ℝ) (u : ℕ → ℝ) (h0 : 0 ≤ p) (hu : ∀ n, 0 ≤ u n) (h1 : u 0 ≤ 1) (hs : ∀ n, u (n + 1) ≤ (1 - p) * u n) :
    ∀ n : ℕ, u n * (1 + n * p) ≤ 1 := by
  intro n; induction n with
  | zero => simpa using h1
  | succ n ih =>
    push_cast
    have a0 : (0 : ℝ) ≤ 1 + (n + 1) * p := by positivity
    have a1 := mul_nonneg (sub_nonneg.2 (hs n)) a0
    have a2 : 0 ≤ u n * (p * p * (n + 1)) := mul_nonneg (hu n) (by positivity)
    linarith

/-! ## 第3章 「ある」と「べき」。F は事実、o は「べき」の有無(1 なら、べきである) -/

/-- 事実をいくら集めても、それだけでは「べき」は出ない。 -/
theorem no_ought (F : ℝ → Prop) (h : ∃ w, F w) : ¬ ∀ w o : ℝ, F w → o = 1 := by
  obtain ⟨w, hw⟩ := h
  intro H
  exact absurd (H w 0 hw) (by norm_num)

/-- 一人に託すことが総体のためになるのは、託された人が受け継ぐ見込み k が境目に届くとき、そのときに限る。 -/
theorem trust_iff (a b k : ℝ) (hb : 0 < b) : 1 - (1 - a) ^ 2 ≤ b * k ↔ (1 - (1 - a) ^ 2) / b ≤ k := by
  rw [div_le_iff₀ hb, mul_comm]

/-- 次の人に託せる見込み m が境目 t に届くなら、自分が続けるかどうかによらず足りる。 -/
theorem handover (k m t : ℝ) (h0 : 0 ≤ k) (hm : m ≤ 1) (ht : t ≤ m) : t ≤ k + (1 - k) * m := by
  have := mul_nonneg h0 (sub_nonneg.2 hm)
  linarith

/-- ほかに n 人の担い手がいるとき、一人が加わって増える見込みは 1/n を超えない。 -/
theorem small_share (a : ℝ) (u : ℕ → ℝ) (h0 : 0 ≤ a) (hu : ∀ n, 0 ≤ u n) (h1 : u 0 = 1) (hs : ∀ n, u (n + 1) = (1 - a) * u n) :
    ∀ n : ℕ, n * (a * u n) ≤ 1 := by
  intro n
  have := wears_out a u h0 hu h1.le (fun n => (hs n).le) n
  linarith [hu n]

/-! ## 第4章 第三者の「べき」。u と v は、三つの選択肢への望みの強さの、二つの読み -/

/-- 同じ行いを説明しながら、新しい場面では違う「べき」を出す、二つの読みがある。 -/
theorem two_wants : ∃ u₁ u₂ u₃ v₁ v₂ v₃ : ℝ, u₂ < u₁ ∧ v₂ < v₁ ∧ u₃ < u₁ ∧ v₁ < v₃ := ⟨2, 1, 0, 1, 0, 2, by norm_num⟩

/-- 何も望んでいない、という読みは、どんな行いとも矛盾しない。 -/
theorem no_want (c : ℝ) (f : ℝ → ℝ) (h : ∀ x, f x = c) : ∀ x y, f y ≤ f x := fun x y => by rw [h, h]

/-- 望みの目盛りを変えても、「べき」は変わらない。 -/
theorem scale_same (a b x y : ℝ) (ha : 0 < a) : a * x + b ≤ a * y + b ↔ x ≤ y := by
  constructor <;> intro h
  · by_contra K
    have := mul_pos ha (sub_pos.2 (not_le.1 K))
    linarith
  · have := mul_nonneg ha.le (sub_nonneg.2 h)
    linarith

/-! ## 第5章 広がること。p は占めている場所の割合、c は広がる速さ、e は絶える速さ -/

/-- 総体が続く釣り合いがあるのは、広がる速さが絶える速さを超えるとき、そのときに限る。 -/
theorem levins_iff (c e : ℝ) (hc : 0 < c) : (∃ p : ℝ, 0 < p ∧ c * p * (1 - p) = e * p) ↔ e < c := by
  constructor
  · rintro ⟨p, hp, h⟩
    have h1 : c * (1 - p) = e := mul_right_cancel₀ hp.ne' (by linarith)
    have := mul_pos hc hp
    linarith
  · intro h
    exact ⟨1 - e / c, sub_pos.2 ((div_lt_one hc).2 h), by field_simp; ring⟩

/-- 釣り合いより少ないあいだは、増えていく。 -/
theorem levins_grow (c e p : ℝ) (hp : 0 < p) (h : e < c * (1 - p)) : 0 < c * p * (1 - p) - e * p := by
  have := mul_pos hp (sub_pos.2 h)
  linarith

/-! ## 第6章 「不滅の魂」。C は過去への取り分の合計、v は一代ごとに生まれる取り分、f は消える割合 -/

/-- 取り分が消えなければ、代の数に比例して積み上がる。 -/
theorem claims_forever (v : ℝ) (C : ℕ → ℝ) (h0 : C 0 = 0) (hs : ∀ n, C (n + 1) = C n + v) : ∀ n : ℕ, C n = n * v := by
  intro n; induction n with
  | zero => rw [h0]; simp
  | succ n ih => rw [hs, ih]; push_cast; ring

/-- 一代ごとに f の割合で消えるなら、v/f を超えない。 -/
theorem claims_fade (f v : ℝ) (C : ℕ → ℝ) (hf : f ≤ 1) (hv : 0 ≤ v) (h0 : C 0 = 0) (hs : ∀ n, C (n + 1) = (1 - f) * C n + v) :
    ∀ n, f * C n ≤ v := by
  intro n; induction n with
  | zero => rw [h0]; linarith
  | succ n ih =>
    rw [hs]
    have := mul_nonneg (sub_nonneg.2 hf) (sub_nonneg.2 ih)
    linarith

/-- 取り分が生まれ続け、いまの人の場所 R に収まるなら、取り分は消えなければならない。 -/
theorem must_forget (R f v : ℝ) (hv : 0 < v) (hR : 0 ≤ R) (h : v ≤ f * R) : 0 < f := by
  by_contra K
  have := mul_nonneg (neg_nonneg.2 (not_lt.1 K)) hR
  linarith

/-! ## 第7章 前提は、矛盾しない -/

/-- この冊の話に出てくる数。 -/
structure World where
  (d h p a t m e c v R f W O : ℚ)

/-- 前提。番号は、ノートの表の番号から 1 を引いたもの。 -/
def World.prem (X : World) : Fin 12 → Prop
  | 0 => 0 < X.d
  | 1 => 0 < X.h
  | 2 => 0 < X.p
  | 3 => 0 < X.a
  | 4 => X.t ≤ X.m
  | 5 => 0 < X.e
  | 6 => X.e < X.c
  | 7 => 0 < X.v
  | 8 => 0 ≤ X.R
  | 9 => X.v ≤ X.f * X.R
  | 10 => X.W = 1
  | 11 => X.W = 1 → X.O = 1

/-- 前提がすべて成り立つ世界。 -/
def ours : World := { d := 1/10, h := 1/2, p := 1/100, a := 1/2, t := 4/5, m := 9/10, e := 1/50, c := 1/20, v := 1, R := 10, f := 1/5, W := 1, O := 1 }

/-- 前提は、矛盾しない。 -/
theorem consistent : ∃ X : World, ∀ i, X.prem i := by
  refine ⟨ours, fun i => ?_⟩
  fin_cases i <;> norm_num [World.prem, ours]

/-- 一つだけを破る世界。 -/
def broken : Fin 12 → World
  | 0 => { ours with d := 0 }
  | 1 => { ours with h := 0 }
  | 2 => { ours with p := 0 }
  | 3 => { ours with a := 0 }
  | 4 => { ours with m := 0 }
  | 5 => { ours with e := 0 }
  | 6 => { ours with c := 0 }
  | 7 => { ours with v := 0 }
  | 8 => { ours with R := -1, f := -1 }
  | 9 => { ours with f := 0 }
  | 10 => { ours with W := 0 }
  | 11 => { ours with O := 0 }

/-- どの前提も、残りの十一からは出ない。 -/
theorem independent (i : Fin 12) : ∃ X : World, ¬ X.prem i ∧ ∀ j, j ≠ i → X.prem j := by
  refine ⟨broken i, ?_, fun j hj => ?_⟩
  · fin_cases i <;> norm_num [World.prem, broken, ours]
  · fin_cases i <;> fin_cases j <;> first | exact absurd rfl hj | norm_num [World.prem, broken, ours]

end LifeOught1
