import Mathlib

/-!
# nirvana_society_1: 「都合の悪い真実はない」は、いつ成り立つか
文責: JRF / 執筆: Claude (Anthropic)。MIT License。
-/

namespace NirvanaSociety1

/-! ## 第1章 四つを同時には持てない -/

/-- 信仰 b が強いほど厚生 W が高く、教えを広めると信仰が下がる(φ b < b)なら、広めて厚生が下がらないことはない。 -/
theorem inconvenient (W φ : ℝ → ℝ) (b : ℝ) (hF : ∀ u v, u < v → W u < W v) (hL : φ b < b) :
    ¬ W b ≤ W (φ b) :=
  not_le.mpr (hF _ _ hL)

/-- 同じことを、教えの側から読む。広めて厚生が下がらないなら、その教えは信仰を下げていない。 -/
theorem genuine_keeps (W φ : ℝ → ℝ) (b : ℝ) (hF : ∀ u v, u < v → W u < W v) (hN : W b ≤ W (φ b)) :
    ¬ φ b < b :=
  fun h => inconvenient W φ b hF h hN

/-- 下の罠。 -/
theorem trap_below (T : ℝ → ℝ) (hT : ∀ u v, u ≤ v → T u ≤ T v) (a x : ℝ) (ha : T a ≤ a) (hx : x ≤ a) :
    ∀ n : ℕ, T^[n] x ≤ a := by
  intro n; induction n with
  | zero => simpa using hx
  | succ n ih => rw [Function.iterate_succ_apply']; exact (hT _ _ ih).trans ha

/-- 上の罠。 -/
theorem trap_above (T : ℝ → ℝ) (hT : ∀ u v, u ≤ v → T u ≤ T v) (b y : ℝ) (hb : b ≤ T b) (hy : b ≤ y) :
    ∀ n : ℕ, b ≤ T^[n] y := by
  intro n; induction n with
  | zero => simpa using hy
  | succ n ih => rw [Function.iterate_succ_apply']; exact hb.trans (hT _ _ ih)

/-- 信仰に二つの落ち着き先があり、教えが下の罠まで信仰を落とすなら、厚生は何期たっても戻らない。 -/
theorem lost_forever (T W : ℝ → ℝ) (a b x y : ℝ) (hT : ∀ u v, u ≤ v → T u ≤ T v)
    (hF : ∀ u v, u < v → W u < W v) (ha : T a ≤ a) (hb : b ≤ T b) (hx : x ≤ a) (hy : b ≤ y) (hab : a < b) :
    ∀ n : ℕ, W (T^[n] x) < W (T^[n] y) := fun n =>
  hF _ _ (((trap_below T hT a x ha hx n).trans_lt hab).trans_le (trap_above T hT b y hb hy n))

/-- 四つの条件。t = 1 は教えが「来世はない」を含むこと、d は信仰の落ち、w は信仰が厚生を支える強さ、b はもとの信仰。 -/
def four (t d w b : ℚ) : Fin 4 → Prop
  | 0 => t = 1
  | 1 => w * b ≤ w * (b - d)
  | 2 => 0 < w
  | 3 => t = 1 → 0 < d

/-- 四つは、同時には成り立たない。 -/
theorem four_clash (t d w b : ℚ) : ¬ ∀ i, four t d w b i := by
  intro h
  have h0 : t = 1 := h 0
  have h1 : w * b ≤ w * (b - d) := h 1
  have h2 : 0 < w := h 2
  have h3 : 0 < d := h 3 h0
  nlinarith [mul_pos h2 h3]

/-- どの一つを外しても、残りの三つは両立する。 -/
theorem three_of_four (i : Fin 4) : ∃ t d w b : ℚ, 0 ≤ d ∧ d ≤ b ∧ b ≤ 1 ∧ 0 ≤ w ∧
    ¬ four t d w b i ∧ ∀ j, j ≠ i → four t d w b j := by
  fin_cases i
  · refine ⟨0, 0, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num [four], fun j hj => ?_⟩
    fin_cases j <;> first | exact absurd rfl hj | norm_num [four]
  · refine ⟨1, 1/2, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num [four], fun j hj => ?_⟩
    fin_cases j <;> first | exact absurd rfl hj | norm_num [four]
  · refine ⟨1, 1/2, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num [four], fun j hj => ?_⟩
    fin_cases j <;> first | exact absurd rfl hj | norm_num [four]
  · refine ⟨1, 0, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num [four], fun j hj => ?_⟩
    fin_cases j <;> first | exact absurd rfl hj | norm_num [four]

/-! ## 第2章 証明も反証もできない -/

/-- 社会の決まり。善の割合が z のとき、次の期の割合が y になる。善を行う人が受ける報い S z が費用 g に届けば全員が善を行い、届かなければ、理由を問わず行う人 u だけが残る。 -/
def Law (S g u z y : ℝ) : Prop := (g ≤ S * z ∧ y = 1) ∨ (S * z < g ∧ y = u)

/-- 善は報われる(因果応報は実在する): 善の報い S z が、費用 g に届いている。 -/
def Karma (S g z : ℝ) : Prop := g ≤ S * z

/-- 同じ決まりのもとで、善が報われる社会も、報われない社会も、続いていく。 -/
theorem two_worlds (S g : ℝ) (hg : 0 < g) (hS : g ≤ S) :
    (Law S g 0 1 1 ∧ Karma S g 1) ∧ (Law S g 0 0 0 ∧ ¬ Karma S g 0) := by
  unfold Law Karma
  exact ⟨⟨Or.inl ⟨by linarith, rfl⟩, by linarith⟩, Or.inr ⟨by linarith, rfl⟩, by linarith⟩

/-- だから、決まりと続いていることからは、「善は報われる」も「報われない」も出てこない。 -/
theorem neither (S g : ℝ) (hg : 0 < g) (hS : g ≤ S) :
    ¬ (∀ z, Law S g 0 z z → Karma S g z) ∧ ¬ (∀ z, Law S g 0 z z → ¬ Karma S g z) := by
  obtain ⟨⟨h1, k1⟩, h0, k0⟩ := two_worlds S g hg hS
  exact ⟨fun h => k0 (h 0 h0), fun h => h 1 h1 k1⟩

/-- 続いていく社会は、この二つしかない。善に満ちていないなら、善は一つもない。 -/
theorem only_two (S g z : ℝ) (h : Law S g 0 z z) (hz : z ≠ 1) : z = 0 := by
  rcases h with ⟨_, k⟩ | ⟨_, k⟩
  · exact absurd k hz
  · exact k

/-- 文を、自分が真(1)か偽(0)かを仮定すると、言っていることの真偽を返す写像 f と見る。「この文は真である」(f v = v)は、真としても偽としてもつじつまが合う。「この文は偽である」(f v = 1 − v)は、どちらも合わない。 -/
theorem truth_teller : (∀ f : ℝ → ℝ, (∀ v, f v = v) → f 1 = 1 ∧ f 0 = 0) ∧
    ∀ f : ℝ → ℝ, (∀ v, f v = 1 - v) → ∀ v, v = 1 ∨ v = 0 → f v ≠ v := by
  refine ⟨fun f h => ⟨h 1, h 0⟩, fun f h v hv k => ?_⟩
  rw [h v] at k
  rcases hv with rfl | rfl <;> norm_num at k

/-- 善に満ちた社会で、教えが善を e だけ減らしたとき、次の期に元へ戻るのは、減ったあとの報い S(1 − e) がまだ g に届くとき、そのときに限る。 -/
theorem margin_iff (S g e y : ℝ) (h : Law S g 0 (1 - e) y) : y = 1 ↔ g ≤ S * (1 - e) := by
  rcases h with ⟨k, hy⟩ | ⟨k, hy⟩
  · exact ⟨fun _ => k, fun _ => hy⟩
  · exact ⟨fun h1 => by linarith, fun h1 => absurd k (not_lt.mpr h1)⟩

/-- 同じ教え(同じ e)が、一方の社会では都合が悪くなく、もう一方では悪い。 -/
theorem same_truth (g e : ℝ) (hg : 0 < g) (he : 0 < e) (he1 : e < 1) :
    ∃ S S' : ℝ, g ≤ S ∧ g ≤ S' ∧ Law S g 0 (1 - e) 1 ∧ Law S' g 0 (1 - e) 0 := by
  have h1 : 0 < 1 - e := by linarith
  refine ⟨g / (1 - e), g, ?_, le_refl g, Or.inl ⟨?_, rfl⟩, Or.inr ⟨?_, rfl⟩⟩
  · rw [le_div_iff₀ h1]; nlinarith
  · rw [div_mul_cancel₀ g h1.ne']
  · nlinarith [mul_pos hg he]

/-! ## 第3章 直し方 -/

/-- 知るだけでは足りない。ほかの人の善 G は自分の行いで変わらないので、悪の得 g が正なら、悪を行うほうが得になる。 -/
theorem knowing_not_enough (G g : ℝ) (hg : 0 < g) : G < G + g := by linarith

/-- 他人の損 h を重さ r で自分のことと感じる人は、g ≤ r h のとき、そのときに限り、善を選んで損をしない。 -/
theorem care_iff (G g h r : ℝ) : G + g - r * h ≤ G ↔ g ≤ r * h := by
  constructor <;> intro k <;> linarith

/-- 慈しみで足りる(r < 1)なら、その悪は負和である。 -/
theorem care_negative_sum (g h r : ℝ) (hh : 0 < h) (hr : r < 1) (hc : g ≤ r * h) : g < h := by nlinarith

/-- 来世の信仰がすべて消え、理由を問わず行う人 u だけが残っても、社会が立ち直るのは、S u が g に届くとき、そのときに限る。 -/
theorem repair_iff (S g u y : ℝ) (hu : u < 1) (h : Law S g u u y) : y = 1 ↔ g ≤ S * u := by
  rcases h with ⟨k, hy⟩ | ⟨k, hy⟩
  · exact ⟨fun _ => k, fun _ => hy⟩
  · exact ⟨fun h1 => by linarith, fun h1 => absurd k (not_lt.mpr h1)⟩

/-- 届いていれば、どんな教えをどれだけ速く広めても、社会は次の期に善に満ちる。 -/
theorem no_inconvenient_truth (S g u z y : ℝ) (hS : 0 ≤ S) (hu : g ≤ S * u) (hz : u ≤ z) (h : Law S g u z y) : y = 1 := by
  have k := hu.trans (mul_le_mul_of_nonneg_left hz hS)
  rcases h with ⟨_, hy⟩ | ⟨h1, _⟩
  · exact hy
  · exact absurd h1 (not_lt.mpr k)

/-- 届いていれば、善が報われない社会は、続いていくことができない。 -/
theorem no_dark_world (S g u z : ℝ) (hS : 0 ≤ S) (hu1 : u ≤ 1) (hu : g ≤ S * u) (h : Law S g u z z) :
    z = 1 ∧ Karma S g z := by
  have hz : z = 1 := by
    rcases h with ⟨_, k⟩ | ⟨h1, k⟩
    · exact k
    · rw [k] at h1; exact absurd h1 (not_lt.mpr hu)
  refine ⟨hz, ?_⟩
  unfold Karma; rw [hz]; exact hu.trans (mul_le_mul_of_nonneg_left hu1 hS)

/-! ## 第4章 移行期の谷 -/

/-- 一期の動き。途中の人 d が谷の深さ m を超えていないとき、来世の信仰 b(1 以下)を手放す速さ l が μ m 以下なら、次の期も超えない。 -/
theorem valley_step (b d l μ m : ℝ) (hb : b ≤ 1) (hl : 0 ≤ l) (hμ : μ ≤ 1) (hd : d ≤ m) (h : l ≤ μ * m) :
    d + l * b - μ * d ≤ m := by
  nlinarith [mul_le_mul_of_nonneg_left hb hl, mul_nonneg (sub_nonneg.mpr hμ) (sub_nonneg.mpr hd)]

/-- だから、谷は何期たっても m より深くならない。 -/
theorem valley_bound (b d : ℕ → ℝ) (l μ m : ℝ) (hb : ∀ n, b n ≤ 1) (hl : 0 ≤ l) (hμ : μ ≤ 1) (h : l ≤ μ * m)
    (h0 : d 0 ≤ m) (hd : ∀ n, d (n + 1) = d n + l * b n - μ * d n) : ∀ n, d n ≤ m := by
  intro n; induction n with
  | zero => exact h0
  | succ n ih => rw [hd]; exact valley_step (b n) (d n) l μ m (hb n) hl hμ ih h

/-- 理解した人 u があれば、途中の人のうち善をやめるのは 1 − u の割合だけなので、谷はそのぶん浅い。 -/
theorem shallow (d u m : ℝ) (hu : u ≤ 1) (hd : d ≤ m) : 1 - (1 - u) * m ≤ 1 - (1 - u) * d := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hd)]

/-- 布施と場の両方に支えられる僧の集まり n が続くには、教えの力 μ が、失われる速さ δ の四倍以上でなければならない。 -/
theorem sangha_needs (n μ δ : ℝ) (hμ : 0 ≤ μ) (h : μ * (n * (1 - n)) = δ) : 4 * δ ≤ μ := by
  nlinarith [mul_nonneg hμ (sq_nonneg (2 * n - 1))]

/-! ## 第5章 直した世界は、矛盾しない -/

/-- 直した世界を決める数。 -/
structure World where
  (t l g h r S u μ m : ℚ)

/-- 数の範囲。 -/
def World.range (W : World) : Prop :=
  0 ≤ W.l ∧ 0 < W.g ∧ 0 < W.h ∧ 0 ≤ W.r ∧ 0 ≤ W.S ∧ 0 ≤ W.u ∧ 0 ≤ W.μ ∧ W.μ ≤ 1 ∧ 0 ≤ W.m

/-- 直した世界の前提。番号はノートの表の番号から 1 を引いたもの。 -/
def World.prem (W : World) : Fin 8 → Prop
  | 0 => W.t = 1
  | 1 => 0 < W.l
  | 2 => W.g ≤ W.r * W.h
  | 3 => W.r < 1
  | 4 => W.g ≤ W.S * W.u
  | 5 => W.u < 1
  | 6 => W.l ≤ W.μ * W.m
  | 7 => W.m < 1

/-- 前提がすべて成り立つ世界。 -/
def village : World := { t := 1, l := 1/10, g := 1/4, h := 1, r := 1/2, S := 1, u := 1/2, μ := 1/2, m := 1/2 }

/-- 直した世界の前提は、矛盾しない。 -/
theorem consistent : ∃ W : World, W.range ∧ ∀ i, W.prem i := by
  refine ⟨village, by norm_num [World.range, village], fun i => ?_⟩
  fin_cases i <;> norm_num [World.prem, village]

/-- 一つだけを破る世界。 -/
def broken : Fin 8 → World
  | 0 => { village with t := 0 }
  | 1 => { village with l := 0 }
  | 2 => { village with r := 0 }
  | 3 => { village with r := 1 }
  | 4 => { village with S := 0 }
  | 5 => { village with u := 1 }
  | 6 => { village with l := 1 }
  | 7 => { village with m := 1 }

/-- どの前提も、残りの七つからは出ない。 -/
theorem independent (i : Fin 8) : ∃ W : World, W.range ∧ ¬ W.prem i ∧ ∀ j, j ≠ i → W.prem j := by
  refine ⟨broken i, ?_, ?_, fun j hj => ?_⟩
  · fin_cases i <;> norm_num [World.range, broken, village]
  · fin_cases i <;> norm_num [World.prem, broken, village]
  · fin_cases i <;> fin_cases j <;> first | exact absurd rfl hj | norm_num [World.prem, broken, village]

end NirvanaSociety1
