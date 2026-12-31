import Mathlib

/-!
# god_theory_2: なぜ作り込むのか ―― 自己を限定する神
文責: JRF / 執筆: Claude (Anthropic)。MIT License。
-/

namespace GodTheory2

/-- 直接に行わせることに代価がないなら、どんな作り込みも、直接に行わせるのに負ける(か並ぶ)。 -/
theorem command_best (g h z : ℝ) (h1 : g ≤ h) (h2 : z ≤ 1) : z * (h - g) ≤ h - g := by
  nlinarith [mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h1)]

/-- 作り込みが勝つのは、独立の値打ち m が、作り込みでこぼれる善より重いとき、そのときに限る。 -/
theorem why_design (g h z m : ℝ) : h - g - m ≤ z * (h - g) ↔ (1 - z) * (h - g) ≤ m := by
  constructor <;> intro H <;> linarith

/-- 心を見ない神の報い: 善を選ばせるには R ≥ g/(a - c) が要り、期待される報いは g を c g/(a - c) だけ超える。 -/
theorem grace (a c g R : ℝ) (h : 0 < a - c) :
    (c * R ≤ a * R - g ↔ g / (a - c) ≤ R) ∧ a * (g / (a - c)) - g = c * g / (a - c) := by
  refine ⟨?_, ?_⟩
  · rw [div_le_iff₀ h]; constructor <;> intro H <;> linarith
  · field_simp; ring

/-- 人が備えるのは、期待される奇跡の率 μ が 1 - c/(dL) 以下のとき、そのときに限る。 -/
theorem samaritan (c d L μ : ℝ) (h : 0 < d * L) : c ≤ d * ((1 - μ) * L) ↔ μ ≤ 1 - c / (d * L) := by
  have e : c / (d * L) * (d * L) = c := div_mul_cancel₀ c h.ne'
  constructor <;> intro H
  · have : c / (d * L) ≤ 1 - μ := by rw [div_le_iff₀ h]; linarith
    linarith
  · nlinarith

/-- 奇跡をあてにして備えをやめた人のところで失われるものは、d μ m までである。 -/
theorem switcher (c d L m μ : ℝ) (h : d * ((1 - μ) * L) < c) :
    -(d * (μ * m)) ≤ c - d * (μ * m + (1 - μ) * L) := by nlinarith

/-- 備えようのない人 A の得が、備えをやめる人 B の損を上回るなら、奇跡は 0 より少しあるほうがよい。 -/
theorem rare (A B L d m μ : ℝ) (h1 : 0 < d) (h2 : 0 < μ) (h3 : B * m < A * (L - m)) :
    0 < A * (d * (μ * (L - m))) - B * (d * (μ * m)) := by
  have := mul_pos (mul_pos h1 h2) (sub_pos.2 h3)
  linarith

/-- 約束が自ずと守られるのは、将来の重み q が G/(G + D) 以上のとき、そのときに限る。 -/
theorem patient (G D q : ℝ) (h1 : 0 < G) (h2 : 0 < D) (h3 : q < 1) :
    G ≤ q / (1 - q) * D ↔ G / (G + D) ≤ q := by
  have a : 0 < 1 - q := by linarith
  rw [div_le_iff₀ (by linarith), div_mul_eq_mul_div, le_div_iff₀ a]
  constructor <;> intro H <;> linarith

/-- 人の備えの線が、全体にとって最善の線と重なるのは、証拠の残り方 s が 1 - m/L のとき、そのときに限る。 -/
theorem fade (d L m s μ : ℝ) (h1 : 0 < d) (h2 : 0 < L) (h3 : 0 < μ) :
    d * ((1 - s * μ) * L) = d * (μ * m + (1 - μ) * L) ↔ s = 1 - m / L := by
  constructor <;> intro H
  · have k : (d * μ) * (s * L - (L - m)) = 0 := by linarith
    have : s * L - (L - m) = 0 := (mul_eq_zero.1 k).resolve_left (mul_pos h1 h3).ne'
    field_simp; linarith
  · subst H; field_simp; ring

/-- 証拠の残り方がその値なら、奇跡は多いほどよい(m ≤ L)。 -/
theorem rescue_more (d L m μ ν : ℝ) (h1 : 0 ≤ d) (h2 : m ≤ L) (h3 : μ ≤ ν) :
    d * (ν * m + (1 - ν) * L) ≤ d * (μ * m + (1 - μ) * L) := by
  have := mul_nonneg h1 (mul_nonneg (sub_nonneg.2 h3) (sub_nonneg.2 h2))
  linarith

/-- 記憶が率 e で入れ替わり、奇跡が率 l で偶然に見えていくとき、釣り合いで残る割合。 -/
theorem stay (e l s : ℝ) (h : 0 < 1 - (1 - e) * (1 - l)) :
    s = e + (1 - e) * ((1 - l) * s) ↔ s = e / (1 - (1 - e) * (1 - l)) := by
  rw [eq_div_iff h.ne']
  constructor <;> intro H <;> linarith

/-- 種火 z が減らないのは、危機で去る人が、救いに出会って加わる人を超えないとき、そのときに限る。 -/
theorem hold_iff (b d r x z : ℝ) (h : 0 < d) :
    z ≤ z - d * ((1 - x) * (b * z)) + d * (x * (r * (1 - z))) ↔ (1 - x) * (b * z) ≤ x * (r * (1 - z)) := by
  constructor <;> intro H
  · by_contra K
    have := mul_pos h (sub_pos.2 (not_le.1 K))
    linarith
  · have := mul_nonneg h.le (sub_nonneg.2 H)
    linarith

/-- 水飲み場に出会う率が u を下回らないかぎり、種火は、率 u での釣り合い v を下回らない。 -/
theorem seed_floor (b d r u v x z : ℝ) (h1 : 0 ≤ d) (h2 : d ≤ 1) (h3 : 0 ≤ b) (h4 : b ≤ 1) (h5 : 0 ≤ r) (h6 : r ≤ 1)
    (h7 : 0 ≤ u) (h8 : u ≤ x) (h9 : x ≤ 1) (h10 : 0 ≤ v) (h11 : v ≤ 1) (h12 : v ≤ z)
    (h13 : (1 - u) * (b * v) = u * (r * (1 - v))) :
    v ≤ z - d * ((1 - x) * (b * z)) + d * (x * (r * (1 - z))) := by
  have a1 := mul_nonneg (sub_nonneg.2 h9) (sub_nonneg.2 h4)
  have a2 := mul_nonneg (h7.trans h8) (sub_nonneg.2 h6)
  have k : 0 ≤ 1 - ((1 - x) * b + x * r) := by linarith
  have k' : 0 ≤ (1 - d) + d * (1 - ((1 - x) * b + x * r)) := add_nonneg (sub_nonneg.2 h2) (mul_nonneg h1 k)
  have a3 := mul_nonneg (sub_nonneg.2 h12) k'
  have a4 := mul_nonneg h1 (mul_nonneg (sub_nonneg.2 h8) (add_nonneg (mul_nonneg h5 (sub_nonneg.2 h11)) (mul_nonneg h3 h10)))
  have a5 : d * ((1 - u) * (b * v)) = d * (u * (r * (1 - v))) := by rw [h13]
  linarith

/-- 水のうち割合 w をくじで置くとき、置く人の目に入らない所(割合 k)に水が届くのは、w > 0 のとき、そのときに限る。 -/
theorem lot_iff (k w : ℝ) (h : 0 < k) : 0 < w * k ↔ 0 < w :=
  ⟨fun H => (mul_pos_iff_of_pos_right h).1 H, fun H => mul_pos H h⟩

/-- くじを混ぜると当たりが減るのは、くじの当たり q が見立ての当たり h より低いとき、そのときに限る。 -/
theorem lot_price (h q w : ℝ) (h1 : 0 < w) : (1 - w) * h + w * q < h ↔ q < h := by
  constructor <;> intro H
  · by_contra K
    have := mul_nonneg h1.le (sub_nonneg.2 (not_lt.1 K))
    linarith
  · have := mul_pos h1 (sub_pos.2 H)
    linarith

/-- 指された所を見て「要る」と読んだとき、当たりがくじより上がるのは、読みが効く(c < a)とき、そのときに限る。 -/
theorem read_iff (a c q : ℝ) (h1 : 0 < q) (h2 : q < 1) (h3 : 0 < q * a + (1 - q) * c) :
    q < q * a / (q * a + (1 - q) * c) ↔ c < a := by
  have k := mul_pos h1 (sub_pos.2 h2)
  rw [lt_div_iff₀ h3]
  constructor <;> intro H
  · by_contra K
    have := mul_nonneg k.le (sub_nonneg.2 (not_lt.1 K))
    linarith
  · have := mul_pos k (sub_pos.2 H)
    linarith

/-- 同じ見聞を同じ確からしさで生む二つの仮説は、見聞のあとも、比が前のままである。 -/
theorem five_minutes (a c s t : ℝ) (h1 : 0 < a) (h2 : 0 < t) (h3 : c = a) : s * a / (t * c) = s / t := by
  subst h3; field_simp

/-- どんな証拠の残り方にも、それを最善とする神の目的がある。 -/
theorem always_purpose (s : ℝ) (_h0 : 0 ≤ s) (h1 : s ≤ 1) :
    ∃ m L : ℝ, 0 ≤ m ∧ 0 < L ∧ s = 1 - m / L :=
  ⟨1 - s, 1, by linarith, by norm_num, by ring⟩

/-- 目的は、比までしか分からない。 -/
theorem purpose_ratio (L m t c d : ℝ) (h1 : 0 < t) (h2 : 0 < L) (h3 : c = t * m) (h4 : d = t * L) :
    1 - c / d = 1 - m / L := by
  subst h3 h4; field_simp

end GodTheory2
