import Mathlib

/-! # 有神論の基本定理 第4冊 両立と、理由を知った人の信仰(theism_theorem_4)

文責: JRF / 執筆: Claude (Anthropic)。MIT License。 -/

namespace TheismTheorem4

/-! ## 第1章 三冊の前提 -/

/-- 一つの社会を決める数。記号はノートの表のとおり(b は β、f は φ)。 -/
structure World where
  (g h R b S p r w c A C f x k v y : ℚ)

/-- 数の範囲。 -/
def World.range (W : World) : Prop :=
  0 < W.g ∧ 0 < W.R ∧ 0 ≤ W.b ∧ 0 ≤ W.S ∧ 0 ≤ W.p ∧ 0 ≤ W.r ∧ W.r ≤ 1 ∧ 0 ≤ W.w ∧ W.w ≤ 1 ∧ 0 < W.c ∧
  0 < W.A ∧ 0 < W.C ∧ 0 ≤ W.f ∧ W.f ≤ 1 ∧ 0 ≤ W.x ∧ W.x ≤ 1 ∧ 0 < W.k ∧ 0 ≤ W.v ∧ 0 ≤ W.y ∧ W.y ≤ 1

/-- 三冊の前提。番号はノートの表の番号から 1 を引いたもの。 -/
def World.prem (W : World) : Fin 10 → Prop
  | 0 => W.g ≤ W.b * W.R
  | 1 => W.p < 1
  | 2 => W.g ≤ W.S * W.p
  | 3 => W.r * W.h < W.g
  | 4 => W.w * W.h < W.g
  | 5 => W.c ≤ W.w * (W.h - W.g)
  | 6 => 0 < W.x
  | 7 => 0 ≤ (1 + W.x) / 2 * W.A - (1 - W.f) * ((1 - (1 + W.x) / 2) * W.C)
  | 8 => W.A < W.C
  | 9 => W.k * W.x ≤ W.v * W.y

/-- 前提がすべて成り立つ社会。 -/
def village : World :=
  { g := 1/2, h := 3/2, R := 1, b := 3/4, S := 2, p := 3/10, r := 1/10, w := 1/10, c := 1/20,
    A := 1, C := 5/4, f := 0, x := 1/2, k := 1/5, v := 2, y := 1/20 }

/-- 三冊の前提は、矛盾しない。 -/
theorem consistent : ∃ W : World, W.range ∧ ∀ i, W.prem i := by
  refine ⟨village, by norm_num [World.range, village], fun i => ?_⟩
  fin_cases i <;> norm_num [World.prem, village]

/-- 一つだけを破る社会。 -/
def broken : Fin 10 → World
  | 0 => { village with b := 1/4 }
  | 1 => { village with p := 1 }
  | 2 => { village with p := 1/10 }
  | 3 => { village with r := 1/2 }
  | 4 => { village with w := 1/2 }
  | 5 => { village with w := 1/100 }
  | 6 => { village with x := 0, f := 1 }
  | 7 => { village with x := 1/10 }
  | 8 => { village with C := 1 }
  | 9 => { village with y := 0 }

/-- どの前提も、残りの九つからは出ない。 -/
theorem independent (i : Fin 10) :
    ∃ W : World, W.range ∧ ¬ W.prem i ∧ ∀ j, j ≠ i → W.prem j := by
  refine ⟨broken i, ?_, ?_, fun j hj => ?_⟩
  · fin_cases i <;> norm_num [World.range, broken, village]
  · fin_cases i <;> norm_num [World.prem, broken, village]
  · fin_cases i <;> fin_cases j <;>
      first | exact absurd rfl hj | norm_num [World.prem, broken, village]

/-- 前提に書かなくてよいもの。悪が負和であること(h > g)と、平時に政治だけで足りること(g ≤ S)は、残りから出る。 -/
theorem redundant (g h S p w c : ℝ) (hS : 0 ≤ S) (hp : p ≤ 1) (hw : 0 ≤ w) (hc : 0 < c)
    (h3 : g ≤ S * p) (h6 : c ≤ w * (h - g)) : g < h ∧ g ≤ S := by
  constructor
  · by_contra H
    nlinarith [mul_nonneg hw (sub_nonneg.mpr (not_lt.mp H))]
  · nlinarith [mul_nonneg hS (sub_nonneg.mpr hp)]

/-! ## 第2章 種火と、見る人 -/

/-- 立て直せるほど政治が強い社会では、救いを止めても善は減らない。だから、善を失うおそれは、救いの費用に届かない。 -/
theorem clash (T : ℝ → ℝ) (g S p k x V : ℝ) (hT : ∀ z, g ≤ S * z → T z = 1) (hS : 0 ≤ S) (hp : p ≤ 1)
    (h : g ≤ S * p) (hk : 0 < k) (hx : 0 < x) : V * (1 - T 1) < k * x := by
  rw [hT 1 (by nlinarith [mul_nonneg hS (sub_nonneg.mpr hp)])]
  nlinarith [mul_pos hk hx]

/-- 種火は、見る人ではない。善への傾き u が現実の良さ o とともに増えるなら、危機(oc)で善を行う人は、
救いが止まっただけの平時(o1 ≥ oc)にも善を行う。 -/
theorem seed_not_watcher (u : ℝ → ℝ) (g oc o1 : ℝ) (hu : ∀ a b, a ≤ b → u a ≤ u b) (ho : oc ≤ o1)
    (hc : g ≤ u oc) : g ≤ u o1 := hc.trans (hu _ _ ho)

/-- 声を上げる人。善が減らなくても、割合 y の人が一人あたり v の痛みを核に与えるなら、救いは続く。 -/
theorem voice (z V k x v y : ℝ) (hv : 0 < v) : V * z - v * y ≤ V * z - k * x ↔ k * x / v ≤ y := by
  rw [div_le_iff₀ hv]; constructor <;> intro H <;> linarith

/-- 核自身が救い一単位に b の値打ちを感じるなら、要る声は (k − b) x / v に減る。b ≥ k なら、声は要らない。 -/
theorem voice_own (z V k b x v y : ℝ) (hv : 0 < v) :
    V * z - v * y ≤ V * z - k * x + b * x ↔ (k - b) * x / v ≤ y := by
  rw [div_le_iff₀ hv]; constructor <;> intro H <;> linarith

/-! ## 第3章 神がいてもいなくても -/

/-- 定理が成り立つこと。悪の割合が減れば、厚生 −q (h − g) は減らない。 -/
def Holds (g h : ℝ) : Prop := ∀ p q, p ≤ q → -q * (h - g) ≤ -p * (h - g)

/-- 定理が成り立つのは、悪が得より損の大きい(または等しい)行いのとき、そのときに限る。 -/
theorem holds_iff (g h : ℝ) : Holds g h ↔ g ≤ h := by
  constructor
  · intro H; have := H 0 1 zero_le_one; linarith
  · intro H p q hpq; nlinarith [mul_nonneg (sub_nonneg.mpr hpq) (sub_nonneg.mpr H)]

/-- 神がいるかどうか(e)と、定理が成り立つかどうかは、四通りとも、ありうる。 -/
theorem four_worlds (e : ℝ) :
    (∃ d g h, d = e ∧ 0 < g ∧ Holds g h) ∧ (∃ d g h, d = e ∧ 0 < g ∧ ¬ Holds g h) :=
  ⟨⟨e, 1, 2, rfl, one_pos, (holds_iff 1 2).mpr (by norm_num)⟩,
   ⟨e, 2, 1, rfl, two_pos, fun H => absurd ((holds_iff 2 1).mp H) (by norm_num)⟩⟩

/-! ## 第4章 理由を知った人の信仰 -/

/-- 見聞 E が神の証拠になるのは、神がいるときのほうが起こりやすい(a > c)とき、そのときに限る。π はもとの信仰。 -/
theorem evidence_iff (s a c : ℝ) (hs : 0 < s) (hs1 : s < 1) (ha : 0 < a) (hc : 0 < c) :
    s < s * a / (s * a + (1 - s) * c) ↔ c < a := by
  have hp : 0 < s * a + (1 - s) * c := by nlinarith [mul_pos hs ha, mul_pos (sub_pos.mpr hs1) hc]
  have hq : 0 < s * (1 - s) := mul_pos hs (sub_pos.mpr hs1)
  rw [lt_div_iff₀ hp]
  constructor <;> intro H
  · by_contra K; nlinarith [mul_nonneg hq.le (sub_nonneg.mpr (not_lt.mp K))]
  · nlinarith [mul_pos hq (sub_pos.mpr H)]

/-- 必要性は証拠にならない。神がいてもいなくても同じ確からしさで起こることは、信仰を上げも下げもしない。 -/
theorem necessity_no_evidence (s a : ℝ) (ha : 0 < a) : s * a / (s * a + (1 - s) * a) = s := by
  have : s * a + (1 - s) * a = a := by ring
  rw [this, mul_div_cancel_right₀ _ ha.ne']

/-- 種火になるはずの人のうち、理由を知って種火でなくなる人の割合 q が、これ以下なら、社会はなお立て直せる。 -/
theorem publish (g S p q : ℝ) (h : 0 < S * p) : g ≤ S * (p * (1 - q)) ↔ q ≤ 1 - g / (S * p) := by
  rw [le_sub_comm, div_le_iff₀ h]; constructor <;> intro H <;> linarith

/-! ## 第5章 二つの掟と、律法 -/

/-- 二つの掟。悪が負和(g < h)の社会で、神を愛する(g ≤ b R)ことと隣人を愛する(w = 1)ことは、両立し、
どちらも他方からは出ない。 -/
theorem two_commands :
    (∃ g h b R w : ℝ, 0 < g ∧ g < h ∧ g ≤ b * R ∧ w = 1) ∧
    (∃ g h b R w : ℝ, 0 < g ∧ g < h ∧ g ≤ b * R ∧ w = 0) ∧
    (∃ g h b R w : ℝ, 0 < g ∧ g < h ∧ ¬ g ≤ b * R ∧ w = 1) :=
  ⟨⟨1, 2, 1, 1, 1, by norm_num⟩, ⟨1, 2, 1, 1, 0, by norm_num⟩, ⟨1, 2, 0, 1, 1, by norm_num⟩⟩

/-- 隣人を自分と同じに思う人は、信仰がなくても、負和の悪を行わない。 -/
theorem neighbour (g h : ℝ) (H : g < h) : 0 < -g + 1 * h := by linarith

/-- 律法は、要る信仰を下げる。自分の行いが善と認められる見込みが q のとき要る信仰は g/(q R)。はっきりした決まりは q を 1 にする。 -/
theorem law_lowers (g q R : ℝ) (hg : 0 ≤ g) (hq : 0 < q) (hq1 : q ≤ 1) (hR : 0 < R) :
    g / R ≤ g / (q * R) :=
  div_le_div_of_nonneg_left hg (mul_pos hq hR) (by nlinarith)

/-- 半分ずつの二つの種火。互いの善が割合 o だけ重なるとき、立て直せるのは、重なりがこれ以上のとき、そのときに限る。 -/
theorem overlap (g S p o : ℝ) (h : 0 < S * p) :
    g ≤ S * (p / 2 + o * (p / 2)) ↔ 2 * g / (S * p) - 1 ≤ o := by
  rw [sub_le_iff_le_add, div_le_iff₀ h]; constructor <;> intro H <;> linarith

/-- 二つ目の種火のうち割合 c が危機を煽り、一人あたり e の善を打ち消すなら、立て直せるのは、c (o + e) がこれ以下のとき、そのときに限る。 -/
theorem incite (g S p o c e : ℝ) (h : 0 < S * p) :
    g ≤ S * (p / 2 + o * ((1 - c) * (p / 2)) - e * (c * (p / 2))) ↔ c * (o + e) ≤ 1 + o - 2 * g / (S * p) := by
  have k : 2 * g / (S * p) * (S * p) = 2 * g := div_mul_cancel₀ _ h.ne'
  constructor <;> intro H <;> nlinarith

end TheismTheorem4
