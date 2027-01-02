import Mathlib

/-!
# god_theory_5: 虚の救いと三人兄弟
文責: JRF / 執筆: Claude (Anthropic)。MIT License。
-/

namespace GodTheory5

/-! ## 第1章 虚の救いと、本人の努力 -/

/-- 他人の功徳 t がただ足されるだけなら、努力 e と f のどちらがよいかは変わらない。 -/
theorem merit_add (v k : ℝ → ℝ) (t e f : ℝ) : v e + t - k e ≤ v f + t - k f ↔ v e - k e ≤ v f - k f := by
  constructor <;> intro h <;> linarith

/-- 線 q に届けば救われるとき、t があれば、要る努力は q − t に減る。 -/
theorem merit_line (e q t : ℝ) : (0 ≤ e ∧ q ≤ e + t) ↔ (0 ≤ e ∧ q - t ≤ e) := by
  constructor <;> rintro ⟨h, h'⟩ <;> exact ⟨h, by linarith⟩

/-- t だけで線に届くなら、どんな努力も、しないより悪い。 -/
theorem merit_enough (q t c e V : ℝ) (h : q ≤ t) (hc : 0 < c) (he : 0 < e) : V - c * e < V ∧ q ≤ 0 + t :=
  ⟨by linarith [mul_pos hc he], by linarith⟩

/-- 一人では割に合わなかった線に、t があれば、努力して届くことが割に合うのは、q − V/c ≤ t のとき、そのときに限る。 -/
theorem hope_iff (V c q t : ℝ) (hc : 0 < c) : 0 ≤ V - c * (q - t) ↔ q - V / c ≤ t := by
  have h : V / c * c = V := div_mul_cancel₀ V hc.ne'
  constructor <;> intro H <;> nlinarith

/-! ## 第2章 誰に向けるか -/

/-- 届く度合い r、益 h の救いを、手間 g の人がやめるのは、「あの世で済む」と見る割合 f が 1 − g/(r h) を超えたとき、そのときに限る。 -/
theorem crowd_iff (r h g f : ℝ) (H : 0 < r * h) : (1 - f) * (r * h) < g ↔ 1 - g / (r * h) < f := by
  have e : g / (r * h) * (r * h) = g := div_mul_cancel₀ g H.ne'
  constructor <;> intro h' <;> nlinarith

/-- 現実の救いがもう届かない人(r = 0)については、f がいくつでも、救う行いは初めから起こらない。 -/
theorem no_crowd_dead (r h g : ℝ) (hr : r = 0) (hg : 0 < g) : ∀ f : ℝ, ¬ g ≤ (1 - f) * (r * h) := by
  intro f; subst hr; simp [hg]

/-- 「あとで供養する」(手間 k、見込む益 f h)が、いま世話をする(手間 g、益 h)より得に見える条件。 -/
theorem later_iff (h g f k : ℝ) : h - g < f * h - k ↔ (1 - f) * h < g - k := by
  constructor <;> intro H <;> linarith

/-- 弔う身内のいない死者の割合 u は、家ごとの供養がどれほど熱心でも(漏れ f ≥ 0)残る。 -/
theorem forgotten (u f : ℝ) (hf : 0 ≤ f) (hu : u ≤ 1) : u ≤ u + (1 - u) * f := by
  nlinarith [mul_nonneg (sub_nonneg.2 hu) hf]

/-! ## 第3章 三人兄弟。i 番目の兄弟について、l i は大人まで生きたときの行く末、y は幼くして死んだときの行く末、z i = 1 は生き延びたこと -/

/-- 「生きれば悪くなる者は早く死なせる」が誰にでも当てはまるなら、次男は生き延びなかったはずである。 -/
theorem brothers (l z : ℝ → ℝ) (y : ℝ) (rule : ∀ i, l i < y → ¬ z i = 1) (h : l 2 < y) : ¬ z 2 = 1 := rule 2 h

/-- 次男の行く末 b の悪さを、まわりへの益 x が埋めれば、生かすほうが全体のためになる。 -/
theorem whole_iff (y b x : ℝ) : y ≤ b + x ↔ y - b ≤ x := by constructor <;> intro h <;> linarith

/-- 神が見込み o i だけで決めるなら、同じ見込みの二人は同じ扱いになる。 -/
theorem same_prospect (F z o : ℝ → ℝ) (h : ∀ i, z i = F (o i)) (e : o 2 = o 3) : z 2 = z 3 := by rw [h, h, e]

/-! ## 第4章 独立のための犠牲か -/

/-- 備えようのない人について、いつも救うほうが、率 u で救うよりよいのは、m < L のとき、そのときに限る。 -/
theorem unable_iff (u m L : ℝ) (hu : u < 1) : m < u * m + (1 - u) * L ↔ m < L := by
  have h : 0 < 1 - u := by linarith
  constructor <;> intro H
  · by_contra h'; nlinarith [mul_nonneg h.le (sub_nonneg.2 (not_lt.1 h'))]
  · nlinarith [mul_pos h (sub_pos.2 H)]

/-- 一人が L を失い、N 人が a ずつ得る。合計が正でも、失う人の分は負のままである。 -/
theorem payer (L N a : ℝ) (h : L < N * a) (hL : 0 < L) : 0 < N * a - L ∧ -L < 0 := ⟨by linarith, by linarith⟩

/-- 誰が失うかを知る前の、一人あたりの見込みなら、合計が正であることと同じになる。 -/
theorem veil_iff (L N a : ℝ) (hN : 0 < N) : 0 < a - L / N ↔ L < N * a := by
  have h : L / N * N = L := div_mul_cancel₀ L hN.ne'
  constructor <;> intro H
  · nlinarith [mul_pos H hN]
  · by_contra h'; nlinarith [mul_nonneg hN.le (sub_nonneg.2 (not_lt.1 h'))]

/-! ## 第5章 師の負け、神の勝ち。s は救われる割合 -/

/-- 外れを師の理論の負けとし、神は計り知れなかったと数えると、神と師の差は 2(1 − s) になる。 -/
theorem teacher_pays (g m s : ℝ) (hg : g = s + (1 - s)) (hm : m = s - (1 - s)) : g - m = 2 * (1 - s) := by
  rw [hg, hm]; ring

/-- 救えたら神のおかげ、救えなければ私の不足、と数えると、差は、s がいくつでも 1 である。 -/
theorem credit_gap (g m s : ℝ) (hg : g = s) (hm : m = -(1 - s)) : g - m = 1 := by
  rw [hg, hm]; ring

/-- 「救えたら神のおかげ、救えなければ私の不足」の二つの欄の和は、ふつうの帳簿 s − (1 − s) と同じである。 -/
theorem one_ledger (g m s : ℝ) (hg : g = s) (hm : m = -(1 - s)) : g + m = s - (1 - s) := by
  rw [hg, hm]; ring

/-- 外れを師の理論の負けとする数え方の和は 2 s で、救えなかった分が消えている。 -/
theorem loss_vanishes (g m s : ℝ) (hg : g = s + (1 - s)) (hm : m = s - (1 - s)) : g + m = 2 * s := by
  rw [hg, hm]; ring

/-- 自分の不足だけを見て選んでも、ふつうの帳簿で選んでも、選ぶものは同じである。 -/
theorem same_choice (s t : ℝ) : -(1 - s) ≤ -(1 - t) ↔ s - (1 - s) ≤ t - (1 - t) := by
  constructor <;> intro H <;> linarith

/-! ## 第6章 諦めるか、引き受けるか -/

/-- 救われない人を見て引き受ける人が w a (1 − x) だけ増え、d x だけ減るとき、落ち着く所は w a/(w a + d) である。 -/
theorem take_up_level (w a d x : ℝ) (h : 0 < w * a + d) :
    x = x + w * a * (1 - x) - d * x ↔ x = w * a / (w * a + d) := by
  rw [eq_div_iff h.ne']; constructor <;> intro H <;> linarith

/-- 引き受ける人が少しでも疲れて抜けるなら(d > 0)、落ち着く所は 1 に届かない。 -/
theorem never_all (w a d : ℝ) (h : 0 ≤ w * a) (hd : 0 < d) : w * a / (w * a + d) < 1 := by
  rw [div_lt_one (by linarith)]; linarith

/-- 引き受けるのに仲間の支えが要る(増え方に x が掛かる)なら、0 でない落ち着き所には、4 d ≤ a が要る。 -/
theorem need_company (a d x : ℝ) (ha : 0 ≤ a) (h : a * x * (1 - x) = d) : 4 * d ≤ a := by
  nlinarith [mul_nonneg ha (sq_nonneg (2 * x - 1))]

/-- 神が救う割合 s を手本にして近づく人々は、s に落ち着く。 -/
theorem imitate (x r s : ℝ) (hr : 0 < r) : x = x + r * (s - x) ↔ x = s := by
  constructor <;> intro H
  · have : r * (s - x) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h <;> linarith
  · rw [H]; ring

/-- 引き受ける人々の落ち着く所が、神の救う割合 s を超えるのは、s d < (1 − s) w a のとき、そのときに限る。 -/
theorem beyond_iff (w a d s : ℝ) (h : 0 < w * a + d) : s < w * a / (w * a + d) ↔ s * d < (1 - s) * (w * a) := by
  rw [lt_div_iff₀ h]; constructor <;> intro H <;> linarith

/-! ## 第7章 前提は、矛盾しない -/

/-- 人の救い x が神のしるしの割合 s を超えて落ち着いているなら、救われない人がいる(s < 1)ことは、書かなくても出る。 -/
theorem leaves (w d x s : ℝ) (hw : 0 ≤ w) (hd : 0 < d) (hx : x * (w + d) = w) (h : s < x) : s < 1 := by
  have : x < 1 := by
    by_contra h'
    nlinarith [mul_nonneg (sub_nonneg.2 (not_lt.1 h')) (by linarith : (0:ℝ) ≤ w + d)]
  linarith

/-- この冊の話に出てくる数。 -/
structure World where
  (b y z m L t w d x s : ℚ)

/-- 前提。番号は、ノートの表の番号から 1 を引いたもの。 -/
def World.prem (W : World) : Fin 9 → Prop
  | 0 => W.b < W.y
  | 1 => W.z = 1
  | 2 => W.m < W.L
  | 3 => 0 < W.t
  | 4 => 0 ≤ W.w
  | 5 => 0 < W.d
  | 6 => W.x * (W.w + W.d) = W.w
  | 7 => 0 ≤ W.s
  | 8 => W.s < W.x

/-- 前提がすべて成り立つ世界。 -/
def ours : World := { b := 0, y := 1, z := 1, m := 1, L := 2, t := 1, w := 1, d := 1, x := 1/2, s := 1/10 }

/-- 前提は、矛盾しない。 -/
theorem consistent : ∃ W : World, ∀ i, W.prem i := by
  refine ⟨ours, fun i => ?_⟩
  fin_cases i <;> norm_num [World.prem, ours]

/-- 一つだけを破る世界。 -/
def broken : Fin 9 → World
  | 0 => { ours with b := 2 }
  | 1 => { ours with z := 0 }
  | 2 => { ours with L := 1 }
  | 3 => { ours with t := 0 }
  | 4 => { ours with w := -2, x := 2 }
  | 5 => { ours with d := 0, x := 1 }
  | 6 => { ours with x := 3/4 }
  | 7 => { ours with s := -1 }
  | 8 => { ours with s := 3/5 }

/-- どの前提も、残りの八つからは出ない。 -/
theorem independent (i : Fin 9) : ∃ W : World, ¬ W.prem i ∧ ∀ j, j ≠ i → W.prem j := by
  refine ⟨broken i, ?_, fun j hj => ?_⟩
  · fin_cases i <;> norm_num [World.prem, broken, ours]
  · fin_cases i <;> fin_cases j <;> first | exact absurd rfl hj | norm_num [World.prem, broken, ours]

end GodTheory5
