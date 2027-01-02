import Mathlib

/-!
# nirvana_society_2: 戒は、この世の報いを建てられるか
文責: JRF / 執筆: Claude (Anthropic)。MIT License。
-/

namespace NirvanaSociety2

/-! ## 第1章 個人の涅槃と、社会。a は修行の力、c は他人の苦を受けとる重さ、z は善を行う人の割合 -/

/-- 落ち着いた苦が零になるのは、他人の苦を受けとらないか、社会が善に満ちているとき、そのときに限る。 -/
theorem nirvana_iff (a c x z : ℝ) (ha : 0 < a) (h : a * x = c * (1 - z)) : x = 0 ↔ c = 0 ∨ z = 1 := by
  constructor
  · intro hx
    subst hx
    rcases mul_eq_zero.1 (by linarith : c * (1 - z) = 0) with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (by linarith)
  · intro hc
    have : a * x = 0 := by rcases hc with h1 | h1 <;> rw [h, h1] <;> ring
    exact (mul_eq_zero.1 this).resolve_left ha.ne'

/-- 受けとる苦が修行の力に見合うなら、苦は m を超えない。 -/
theorem small_pain (a c m x z : ℝ) (ha : a ≤ 1) (hx : x ≤ m) (h : c * (1 - z) ≤ a * m) :
    (1 - a) * x + c * (1 - z) ≤ m := by
  have := mul_le_mul_of_nonneg_left hx (sub_nonneg.2 ha)
  linarith

/-- 誰の苦も零で、善を行う人が一人もおらず、善が報われない社会がある。 -/
theorem solitary_world (S a g : ℝ) (hg : 0 < g) : ∃ c x z : ℝ, a * x = c * (1 - z) ∧ x = 0 ∧ z = 0 ∧ S * z < g :=
  ⟨0, 0, 0, by ring, rfl, rfl, by linarith⟩

/-! ## 第2章 戒が、この世の報いを建てる。b は来世の信仰、s はこの世の報い -/

/-- 一期分: 報いの育つ速さ r が、信仰の去る速さ l 以上なら、去った分はこの世の報いが埋めている。 -/
theorem bridge_step (K l r x y : ℝ) (h2 : l ≤ r) (h3 : r ≤ 1) (hK : 0 ≤ K) (hx : 0 ≤ x) (h : K * (1 - x) ≤ y) :
    K * (1 - (1 - l) * x) ≤ (1 - r) * y + r * K := by
  have a1 := mul_nonneg (sub_nonneg.2 h3) (sub_nonneg.2 h)
  have a2 := mul_nonneg hK (mul_nonneg (sub_nonneg.2 h2) hx)
  linarith

/-- 来世の信仰は、0 と 1 のあいだで薄れていく。 -/
theorem fades (l : ℝ) (b : ℕ → ℝ) (h1 : 0 ≤ l) (h2 : l ≤ 1) (h0 : b 0 = 1) (hb : ∀ n, b (n + 1) = (1 - l) * b n) :
    ∀ n, 0 ≤ b n ∧ b n ≤ 1 := by
  intro n; induction n with
  | zero => rw [h0]; norm_num
  | succ n ih =>
    rw [hb]
    have a1 := mul_nonneg (sub_nonneg.2 h2) ih.1
    have a2 := mul_nonneg h1 ih.1
    exact ⟨a1, by linarith [ih.2]⟩

/-- 何期たっても、去った信仰の分は、この世の報いが埋めている。 -/
theorem covered (K l r : ℝ) (b s : ℕ → ℝ) (h1 : 0 ≤ l) (h2 : l ≤ r) (h3 : r ≤ 1) (hK : 0 ≤ K) (h0 : b 0 = 1) (hs0 : 0 ≤ s 0)
    (hb : ∀ n, b (n + 1) = (1 - l) * b n) (hs : ∀ n, s (n + 1) = (1 - r) * s n + r * K) : ∀ n, K * (1 - b n) ≤ s n := by
  intro n; induction n with
  | zero => rw [h0]; linarith
  | succ n ih =>
    rw [hb, hs]
    exact bridge_step K l r _ _ h2 h3 hK (fades l b h1 (h2.trans h3) h0 hb n).1 ih

/-- 戒が報いを建てる速さが、信仰の去る速さに負けなければ、善の理由は一期も途切れない。 -/
theorem race (H K g l r : ℝ) (b s : ℕ → ℝ) (h1 : 0 ≤ l) (h2 : l ≤ r) (h3 : r ≤ 1) (hK : 0 ≤ K) (h0 : b 0 = 1) (hs0 : 0 ≤ s 0)
    (hb : ∀ n, b (n + 1) = (1 - l) * b n) (hs : ∀ n, s (n + 1) = (1 - r) * s n + r * K) (hH : g ≤ H) (hg : g ≤ K) :
    ∀ n, g ≤ H * b n + s n := by
  intro n
  have a1 := covered K l r b s h1 h2 h3 hK h0 hs0 hb hs n
  obtain ⟨a2, a3⟩ := fades l b h1 (h2.trans h3) h0 hb n
  have a4 := mul_nonneg (sub_nonneg.2 hH) a2
  have a5 := mul_nonneg (sub_nonneg.2 hg) (sub_nonneg.2 a3)
  linarith

/-- 速さが負けていれば、行き着く先は同じように足りていても、途中で途切れることがある。 -/
theorem too_fast : ∃ H K g l r : ℝ, g ≤ H ∧ g ≤ K ∧ 0 < r ∧ r < l ∧ l ≤ 1 ∧ H * (1 - l) + r * K < g :=
  ⟨2, 2, 1, 4 / 5, 1 / 10, by norm_num⟩

/-! ## 第3章 軽い罪と重い罪、荒廃世界の幻想 -/

/-- 片方を軽くすると他方が重くなる手段一つでは、両方をよくすることはできない。 -/
theorem one_lever (a b t : ℝ) (ha : 0 < a) (hb : 0 < b) : ¬(0 < a * t ∧ 0 < -b * t) := by
  rintro ⟨h1, h2⟩
  have a1 := mul_pos hb h1
  have a2 := mul_pos ha h2
  linarith

/-- 両方に効く二つ目の手段があれば、両方を、望むだけよくできる。二つ目は、必ず正の向きに使う。 -/
theorem two_levers (a b c d p q : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (hp : 0 < p) (hq : 0 < q) :
    ∃ t e : ℝ, 0 < e ∧ a * t + c * e = p ∧ -b * t + d * e = q := by
  have hD : 0 < a * d + b * c := by positivity
  exact ⟨(d * p - c * q) / (a * d + b * c), (b * p + a * q) / (a * d + b * c), by positivity, by field_simp; ring, by field_simp; ring⟩

/-- 世の中が m だけ悪く見えていても善が保たれるのは、m が余裕 z − g/S 以下のとき、そのときに限る。 -/
theorem illusion_iff (S g m z : ℝ) (hS : 0 < S) : g ≤ S * (z - m) ↔ m ≤ z - g / S := by
  have k : g / S * S = g := div_mul_cancel₀ g hS.ne'
  constructor <;> intro h
  · by_contra K
    have := mul_pos hS (sub_pos.2 (not_le.1 K))
    linarith
  · have := mul_nonneg hS.le (sub_nonneg.2 h)
    linarith

/-- 善が報われている社会も、十分に悪く見えれば崩れ、崩れたあとは、本当に報われない。 -/
theorem self_fulfilling (S g : ℝ) (hg : 0 < g) (h : g < S) :
    ∃ m : ℝ, 0 < m ∧ m < 1 ∧ g ≤ S * 1 ∧ S * (1 - m) < g ∧ S * 0 < g := by
  have hS : 0 < S := hg.trans h
  have k : g / S * S = g := div_mul_cancel₀ g hS.ne'
  have a1 : 0 < g / S := div_pos hg hS
  have a2 : g / S < 1 := (div_lt_one hS).2 h
  exact ⟨1 - g / S / 2, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-! ## 第4章 涅槃は集団で致る。p は仲間どうしで会う割合、q は全体の中の人数の割合 -/

/-- 仲間どうしで会う割合が g/S に届く集まりは、外がどうであっても、善を保ち続ける。 -/
theorem cohesive (S g p : ℝ) (o y : ℕ → ℝ) (hS : 0 ≤ S) (hp : p ≤ 1) (h : g ≤ S * p) (ho : ∀ n, 0 ≤ o n) (h0 : y 0 = 1)
    (hy : ∀ n, g ≤ S * (p * y n + (1 - p) * o n) → y (n + 1) = 1) : ∀ n, y n = 1 := by
  intro n; induction n with
  | zero => exact h0
  | succ n ih =>
    apply hy
    rw [ih]
    have := mul_nonneg hS (mul_nonneg (sub_nonneg.2 hp) (ho n))
    linarith

/-- 同じ人数でも、散らばれば、q が g/S に届かないかぎり、次の期に善をやめる。 -/
theorem scattered (S g q : ℝ) (hS : 0 < S) : S * (q * 1 + (1 - q) * 0) < g ↔ q < g / S := by
  rw [lt_div_iff₀ hS]
  constructor <;> intro h <;> linarith

/-- 集まりを保ちながら外の人も加えられる会い方があるのは、q が g/S に届くとき、そのときに限る。 -/
theorem door_iff (S g q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    (∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧ g ≤ S * p ∧ g ≤ S * (q * (1 - p) / (1 - q))) ↔ g ≤ S * q := by
  have hq := sub_pos.2 h1
  constructor
  · rintro ⟨p, -, -, h3, h4⟩
    have k : q * (1 - p) / (1 - q) * (1 - q) = q * (1 - p) := div_mul_cancel₀ _ hq.ne'
    have a1 := mul_nonneg h0.le (sub_nonneg.2 h3)
    have a2 := mul_nonneg hq.le (sub_nonneg.2 h4)
    have a3 : S * (q * (1 - p) / (1 - q) * (1 - q)) = S * (q * (1 - p)) := by rw [k]
    linarith
  · intro h
    exact ⟨q, h0.le, h1.le, h, by rwa [mul_div_cancel_right₀ _ hq.ne']⟩

/-! ## 第5章 捨て扶持。k は生産する人の要る分、F は僧の扶持、D は凶作で減る分 -/

/-- 僧が扶持を譲るなら、社会は、D が F 以下の凶作に耐える。 -/
theorem buffer_iff (D F k : ℝ) : k ≤ (k + F) - D ↔ D ≤ F := by constructor <;> intro h <;> linarith

/-- 扶持も必要な分とみなすなら、どんなに小さな凶作にも足りなくなる。 -/
theorem sacred_need (D F k : ℝ) (hD : 0 < D) : ¬ k + F ≤ (k + F) - D := by intro h; linarith

/-- 備えは、僧の扶持 f m と、働く人の余力 h (1 − m) の小さいほうで、f h/(f + h) を超えられない。 -/
theorem buffer_peak (f h m : ℝ) (hf : 0 < f) (hh : 0 < h) : ¬(f * h / (f + h) < f * m ∧ f * h / (f + h) < h * (1 - m)) := by
  rintro ⟨h1, h2⟩
  have k : f * h / (f + h) * (f + h) = f * h := div_mul_cancel₀ _ (by positivity)
  have a1 := mul_pos hh (sub_pos.2 h1)
  have a2 := mul_pos hf (sub_pos.2 h2)
  linarith

/-- 誰も相手の暮らしを羨まない扶持 f があるのは、僧になる人のほうが、働く手間を重く感じるとき、そのときに限る。 -/
theorem no_envy (a b w : ℝ) : (∃ f : ℝ, f ≤ w - a ∧ w - b ≤ f) ↔ a ≤ b :=
  ⟨fun ⟨f, h1, h2⟩ => by linarith, fun h => ⟨w - a, le_rfl, by linarith⟩⟩

/-- 譲る側の僧は、破綻の見込みが小さいほど得をする。 -/
theorem aligned (f p q : ℝ) (hf : 0 < f) (h : p < q) : (1 - q) * f < (1 - p) * f := by
  have := mul_pos (sub_pos.2 h) hf
  linarith

/-! ## 第6章 前提は、矛盾しない -/

/-- 他人の苦を受けとる人は、社会に悪が残っているかぎり、苦が零にならない。 -/
theorem still_hurts (a c x z : ℝ) (ha : 0 < a) (hc : 0 < c) (hz : z < 1) (h : a * x = c * (1 - z)) : 0 < x := by
  have := mul_pos hc (sub_pos.2 hz)
  exact pos_of_mul_pos_right (h ▸ this) ha.le

/-- この冊の話に出てくる数。 -/
structure World where
  (a c z H K s g l r S p q D F : ℚ)

/-- 前提。番号は、ノートの表の番号から 1 を引いたもの。 -/
def World.prem (W : World) : Fin 12 → Prop
  | 0 => 0 < W.a
  | 1 => 0 < W.c
  | 2 => W.z < 1
  | 3 => W.g ≤ W.H
  | 4 => W.g ≤ W.K
  | 5 => W.s < W.g
  | 6 => 0 < W.l
  | 7 => W.l ≤ W.r
  | 8 => W.g ≤ W.S * W.p
  | 9 => W.S * W.q < W.g
  | 10 => 0 < W.D
  | 11 => W.D ≤ W.F

/-- 前提がすべて成り立つ世界。 -/
def ours : World := { a := 1/2, c := 1/2, z := 1/2, H := 2, K := 3, s := 1/2, g := 1, l := 1/10, r := 1/5, S := 2, p := 3/4, q := 1/10, D := 1/10, F := 1/5 }

/-- 前提は、矛盾しない。 -/
theorem consistent : ∃ W : World, ∀ i, W.prem i := by
  refine ⟨ours, fun i => ?_⟩
  fin_cases i <;> norm_num [World.prem, ours]

/-- 一つだけを破る世界。 -/
def broken : Fin 12 → World
  | 0 => { ours with a := 0 }
  | 1 => { ours with c := 0 }
  | 2 => { ours with z := 1 }
  | 3 => { ours with H := 0 }
  | 4 => { ours with K := 0 }
  | 5 => { ours with s := 1 }
  | 6 => { ours with l := 0 }
  | 7 => { ours with r := 0 }
  | 8 => { ours with p := 0 }
  | 9 => { ours with q := 1 }
  | 10 => { ours with D := 0 }
  | 11 => { ours with F := 0 }

/-- どの前提も、残りの十一からは出ない。 -/
theorem independent (i : Fin 12) : ∃ W : World, ¬ W.prem i ∧ ∀ j, j ≠ i → W.prem j := by
  refine ⟨broken i, ?_, fun j hj => ?_⟩
  · fin_cases i <;> norm_num [World.prem, broken, ours]
  · fin_cases i <;> fin_cases j <;> first | exact absurd rfl hj | norm_num [World.prem, broken, ours]

end NirvanaSociety2
