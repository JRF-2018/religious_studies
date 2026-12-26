import Mathlib

/-! # 有神論の基本定理 第3冊 誰が信じるべきか(theism_theorem_3)

文責: JRF / 執筆: Claude (Anthropic)。MIT License。 -/

namespace TheismTheorem3

/-! ## 第1章 信じる人と信じない人 -/

/-- 信じる人の割合 p の社会の善の割合。u は信じる人の、v は信じない人の善の割合。 -/
def crowd (p u v : ℝ) : ℝ := p * u + (1 - p) * v

/-- 信じる人が多いほど、善の割合は小さくならない。 -/
theorem crowd_mono (p q u v : ℝ) (hpq : p ≤ q) (hvu : v ≤ u) : crowd p u v ≤ crowd q u v := by
  unfold crowd; nlinarith [mul_nonneg (sub_nonneg.mpr hpq) (sub_nonneg.mpr hvu)]

/-- 平時。政治が十分に強ければ(g ≤ S)、善に満ちた社会は、信じる人の割合によらず、そのまま続く。 -/
theorem peace (T : ℝ → ℝ) (g S : ℝ) (hT : ∀ z, g ≤ S * z → T z = 1) (hS : g ≤ S) :
    ∀ n : ℕ, T^[n] 1 = 1 := by
  intro n; induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih]; exact hT 1 (by linarith)

/-- 立て直せない。信じる人が g/S より少なければ、善のない所からは、いつまでも p を超えない。 -/
theorem no_restart (T : ℝ → ℝ) (g S p : ℝ) (hT : ∀ z, S * z < g → T z = p) (hS : 0 ≤ S)
    (hp : 0 ≤ p) (h : S * p < g) : ∀ n : ℕ, T^[n] 0 ≤ p := by
  intro n; induction n with
  | zero => simpa using hp
  | succ n ih =>
    rw [Function.iterate_succ_apply', hT _ (by nlinarith [mul_nonneg hS (sub_nonneg.mpr ih)])]

/-- 立て直せる。信じる人が g/S 以上いれば、善のない所からでも、二期ののちには善に満ちる。 -/
theorem restart (T : ℝ → ℝ) (g S p : ℝ) (h1 : ∀ z, g ≤ S * z → T z = 1)
    (h0 : ∀ z, S * z < g → T z = p) (hg : 0 < g) (hS : 0 ≤ S) (hp : p ≤ 1) (h : g ≤ S * p) :
    ∀ n : ℕ, T^[n] (T (T 0)) = 1 := by
  have e : T (T 0) = 1 := by rw [h0 0 (by linarith), h1 p h]
  intro n; induction n with
  | zero => simpa using e
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    exact h1 1 (by nlinarith [mul_nonneg hS (sub_nonneg.mpr hp)])

/-! ## 第2章 逆・有神論の定理 -/

/-- 行いからは区別できない。強さ s の政治に従う人は、信仰 s/R の人と、どの誘惑 g にも同じに振る舞う。 -/
theorem as_if (R s : ℝ) (hR : 0 < R) (hs : 0 ≤ s) :
    ∃ b, 0 ≤ b ∧ ∀ g, (g ≤ b * R ↔ g ≤ s) :=
  ⟨s / R, by positivity, fun g => by rw [div_mul_cancel₀ _ hR.ne']⟩

/-- 逆定理。良い話の割合が (z + x)/2 のとき、見聞が信仰を下げないのは、救い x が 2C/(A+C) − z 以上のとき、そのときに限る。 -/
theorem converse (z x A C : ℝ) (h : 0 < A + C) :
    0 ≤ (z + x) / 2 * A - (1 - (z + x) / 2) * C ↔ 2 * C / (A + C) - z ≤ x := by
  rw [sub_le_iff_le_add, div_le_iff₀ h]; constructor <;> intro H <;> linarith

/-- 善だけでは足りない。悪い話のほうが重ければ、救いのない社会では、善に満ちていても、見聞は信仰を下げる。 -/
theorem good_not_enough (z A C : ℝ) (hA : 0 < A) (hAC : A < C) (hz : z ≤ 1) :
    z / 2 * A - (1 - z / 2) * C < 0 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hz) (add_pos hA (hA.trans hAC)).le]

/-! ## 第3章 核となる層 -/

/-- 思い違いをした核。人々の読み替え率を実際(u)より高い v と見て、ちょうど足りるだけの現実を用意すると、必ず足りない。 -/
theorem misjudge (u v l A C : ℝ) (huv : u < v) (hv : v ≤ 1) (hA : 0 < A) (hC : 0 < C) (hl : l < A) :
    (l + (1 - v) * C) / (A + (1 - v) * C) * A
      - (1 - u) * ((1 - (l + (1 - v) * C) / (A + (1 - v) * C)) * C) < l := by
  have hp : 0 < A + (1 - v) * C := by nlinarith [mul_nonneg (sub_nonneg.mpr hv) hC.le]
  have e : (l + (1 - v) * C) / (A + (1 - v) * C) * A
      - (1 - u) * ((1 - (l + (1 - v) * C) / (A + (1 - v) * C)) * C)
      = l - (v - u) * C * (A - l) / (A + (1 - v) * C) := by field_simp; ring
  rw [e]
  have : 0 < (v - u) * C * (A - l) / (A + (1 - v) * C) :=
    div_pos (mul_pos (mul_pos (sub_pos.mpr huv) hC) (sub_pos.mpr hl)) hp
  linarith

/-- 見る人が m だけいる社会で、理解する核が救い x を続けるのは、m が k x / (V (z₁ − z₀)) 以上のとき、そのときに限る。 -/
theorem watchers (m V zb z1 z0 k x : ℝ) (hV : 0 < V) (hz : z0 < z1) :
    V * ((1 - m) * zb + m * z0) ≤ V * ((1 - m) * zb + m * z1) - k * x
      ↔ k * x / (V * (z1 - z0)) ≤ m := by
  rw [div_le_iff₀ (mul_pos hV (sub_pos.mpr hz))]; constructor <;> intro H <;> linarith

/-- 核自身が、救い一単位に b の値打ちを感じるなら、救いを続けるのに要る見る人は (k − b) x / (V (z₁ − z₀)) に減る。 -/
theorem own_value (m V zb z1 z0 k b x : ℝ) (hV : 0 < V) (hz : z0 < z1) :
    V * ((1 - m) * zb + m * z0) ≤ V * ((1 - m) * zb + m * z1) - k * x + b * x
      ↔ (k - b) * x / (V * (z1 - z0)) ≤ m := by
  rw [div_le_iff₀ (mul_pos hV (sub_pos.mpr hz))]; constructor <;> intro H <;> linarith

/-- 核自身の値打ちが費用に届けば(k ≤ b)、見る人が一人もいなくても、救いを続けるほうがよい。 -/
theorem own_enough (V z k b x : ℝ) (hb : k ≤ b) (hx : 0 ≤ x) : V * z ≤ V * z - k * x + b * x := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hb) hx]

/-- 学んだことは忘れられる。毎期、割合 e だけ平時の見え方 d に近づくなら、危機で学んだ q は、等比で d に戻っていく。 -/
theorem forget (T : ℝ → ℝ) (d e q : ℝ) (hT : ∀ t, T t = t + e * (d - t)) :
    ∀ n : ℕ, T^[n] q - d = (1 - e) ^ n * (q - d) := by
  intro n; induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', hT, pow_succ]
    linear_combination (1 - e) * ih

/-! ## 第4章 兄弟愛 -/

/-- 一人で行う。信仰も政治もないとき、善を行うのに要る、他人一人への思いの重さは g/h。 -/
theorem do_love (g h w : ℝ) (hh : 0 < h) : 0 ≤ -g + w * h ↔ g / h ≤ w := by
  rw [div_le_iff₀ hh]; constructor <;> intro H <;> linarith

/-- 皆で決める。全員が善を行う取り決めに賛成するのに要る重さ。e は、悪に満ちた社会で本人が受ける害の割合。 -/
theorem decide_love (g h w e n : ℝ) (hn : 1 < n) (hg : g < h) :
    0 ≤ e * h - g + w * ((n - 1) * (h - g)) ↔ (g - e * h) / ((n - 1) * (h - g)) ≤ w := by
  rw [div_le_iff₀ (mul_pos (sub_pos.mpr hn) (sub_pos.mpr hg))]
  constructor <;> intro H <;> linarith

/-- 害をまったく受けない人(e = 0)でも、人数が足りれば、賛成に要る重さは、一人で行うときより小さい。 -/
theorem decide_easier (g h n : ℝ) (h0 : 0 ≤ g) (hh : 0 < h) (hn : h ≤ (n - 1) * (h - g)) :
    g / ((n - 1) * (h - g)) ≤ g / h :=
  div_le_div_of_nonneg_left h0 hh hn

/-- 自分だけを思う人は、大きな社会では、取り決めのために働かない。 -/
theorem work_selfish (g h c n : ℝ) (hn : 0 < n) (hc : h - g < c * n) : (h - g) / n < c := by
  rwa [div_lt_iff₀ hn]

/-- 他人を思う人の働く理由は、社会がどれだけ大きくても w (h − g) を下回らない。 -/
theorem work_love (g h w n : ℝ) (hn : 0 < n) (hw : w ≤ 1) (hg : g < h) :
    w * (h - g) ≤ (h - g) * (1 + w * (n - 1)) / n := by
  rw [le_div_iff₀ hn]; nlinarith [mul_nonneg (sub_nonneg.mpr hw) (sub_pos.mpr hg).le]

/-! ## 第5章 他人は善という錯覚 -/

/-- 隠された悪の割合 i の社会で、善に見える人の割合。 -/
def veil (i z : ℝ) : ℝ := z + i * (1 - z)

/-- 敷居 t に届くのに要る錯覚の大きさ。 -/
theorem climb (i z t : ℝ) (hz : z < 1) : t ≤ veil i z ↔ (t - z) / (1 - z) ≤ i := by
  unfold veil; rw [div_le_iff₀ (sub_pos.mpr hz)]; constructor <;> intro H <;> linarith

/-- 善が増えるほど、見かけと実際の差は小さくなる。 -/
theorem veil_gap (i y z : ℝ) (hi : 0 ≤ i) (hzy : z ≤ y) : veil i y - y ≤ veil i z - z := by
  unfold veil; nlinarith [mul_nonneg hi (sub_nonneg.mpr hzy)]

/-- 登り切ったあとなら、錯覚を外しても落ちない。 -/
theorem unveil (T : ℝ → ℝ) (t z : ℝ) (hT : ∀ u, t ≤ u → t ≤ T u) (hz : t ≤ z) :
    ∀ n : ℕ, t ≤ T^[n] z := by
  intro n; induction n with
  | zero => simpa using hz
  | succ n ih => rw [Function.iterate_succ_apply']; exact hT _ ih

/-- 悪い話を隠すことは、悪い話を読み替え率 i (A + C)/C で数えないことと同じ。 -/
theorem veil_ledger (i o A C : ℝ) (hC : 0 < C) :
    veil i o * A - (1 - veil i o) * C = o * A - (1 - i * (A + C) / C) * ((1 - o) * C) := by
  unfold veil; field_simp; ring

/-! ## 第6章 報いの精算 -/

/-- 善い行いのうち、知られる割合が q でも、知られた行いに g/q を払えば、平均では精算でき、その費用は、善が生む益で足りる。 -/
theorem settle (q z g h : ℝ) (hq : 0 < q) (hz : 0 ≤ z) (hg : g ≤ h) :
    q * (g / q) = g ∧ q * z * (g / q) ≤ z * h := by
  have e : q * (g / q) = g := mul_div_cancel₀ g hq.ne'
  refine ⟨e, ?_⟩
  have : q * z * (g / q) = z * (q * (g / q)) := by ring
  rw [this, e]; exact mul_le_mul_of_nonneg_left hg hz

end TheismTheorem3
