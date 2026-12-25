import Mathlib

/-!
# god_theory_1: 全知と全能 ―― Extension のあいだ
文責: JRF / 執筆: Claude (Anthropic)。MIT License。
-/

namespace GodTheory1

/-- G1a(Pike 1965 の形): 知は事実を含意し(hf)、神の過去の知は選べる世界のどれでも同じで(hfix)、
いま神が A をすると知っているなら(hk)、A をしない世界は選べない。 -/
theorem pike {W : Type*} (K A R : W → Prop) (w0 : W)
    (hf : ∀ w, K w → A w) (hk : K w0) (hfix : ∀ w, R w → (K w ↔ K w0)) :
    ¬ ∃ w, R w ∧ ¬ A w := by
  rintro ⟨w, hR, hA⟩
  exact hA (hf w ((hfix w hR).mpr hk))

/-- G1b(石の逆説): 誰にも持ち上げられない石があれば、神もそれを持ち上げられない。 -/
theorem stone {X S : Type*} (L : X → S → Prop) (g : X) :
    ¬ ((∀ s, L g s) ∧ ∃ s, ∀ x, ¬ L x s) := by
  rintro ⟨hg, s, hs⟩
  exact hs g (hg s)
/-- 皇帝的な実効の全知: 予想が当たるか(k)、外れてもくつがえせるか(p)。 -/
def kappa (k p : ℝ) : ℝ := 1 - (1 - k) * (1 - p)

/-- G2/G3: 両立の境界 k + p = 1 の上では、実効の全知は 3/4 以上。 -/
theorem kappa_on_boundary (k : ℝ) : 3 / 4 ≤ kappa k (1 - k) := by
  unfold kappa
  nlinarith [sq_nonneg (k - 1 / 2)]

/-- 実効の全知は、k と p のどちらについても増える(上に閉じた集合を作る)。 -/
theorem kappa_mono {k p k' p' : ℝ} (hk : k ≤ k') (hp : p ≤ p')
    (hk1 : k' ≤ 1) (hp1 : p ≤ 1) : kappa k p ≤ kappa k' p' := by
  unfold kappa
  nlinarith [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hp1),
             mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hk1)]
/-- G3a: 文脈で切り替える表象(法の文脈では k = 1、災害の文脈では p = 1)は、
両立の境界の上のどの一貫した表象 (k, 1 - k) よりも、厚生が小さくない。 -/
theorem gate_ge_consistent (F G : ℝ → ℝ) (hF : Monotone F) (hG : Monotone G)
    {π k : ℝ} (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1) (hk0 : 0 ≤ k) (hk1 : k ≤ 1) :
    π * F k + (1 - π) * G (1 - k) ≤ π * F 1 + (1 - π) * G 1 := by
  have h1 : F k ≤ F 1 := hF hk1
  have h2 : G (1 - k) ≤ G 1 := hG (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left h1 hπ0, mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hπ1)]
/-- G3b: 善が凸(二乗)なら、一貫した表象の厚生は、端点の値を結ぶ線分以下になる。
つまり、一貫した設計者は角(どちらかの Extension)を選ぶ。 -/
theorem corner_quad {π k : ℝ} (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1) (hk0 : 0 ≤ k) (hk1 : k ≤ 1) :
    π * k ^ 2 + (1 - π) * (1 - k) ^ 2 ≤ π * k + (1 - π) * (1 - k) := by
  nlinarith [mul_nonneg hπ0 (mul_nonneg hk0 (sub_nonneg.mpr hk1)),
             mul_nonneg (sub_nonneg.mpr hπ1) (mul_nonneg hk0 (sub_nonneg.mpr hk1))]
/-- G10a: 二つの必要しか持たない神像の組は、三つ目の必要の重みのぶんだけ損をする。
三つ目のまとまりを持つのが得なのは、その重み w3 が維持費 c より大きいとき、そのときに限る。 -/
theorem third_module (w1 w2 w3 c : ℝ) :
    (w1 + w2) - 2 * c < (w1 + w2 + w3) - 3 * c ↔ c < w3 := by
  constructor <;> intro H <;> linarith
/-- G3c(床): 信じる強さ β が床 β_f を割らず、床での切り替えの厚生が一貫した表象の最大値以上なら、
切り替えは常に負けない。 -/
theorem floor_dominates {β βf Wg Wc : ℝ} (hβ : βf ≤ β) (hWg : 0 ≤ Wg) (hfl : Wc ≤ βf * Wg) :
    Wc ≤ β * Wg := by
  nlinarith [mul_le_mul_of_nonneg_right hβ hWg]
/-- 記録からの善性の信念。g0 は善である事前の確からしさ、a はくつがえす力なしでも悪い神の記録が
善く残る確率、p はくつがえす力。善い神の記録は必ず善く残るとする。 -/
noncomputable def goodness (g0 a p : ℝ) : ℝ := g0 / (g0 + (1 - g0) * (a + (1 - a) * p))

/-- G2'a: くつがえす力が完全(p = 1)なら、善の記録は善性について何も教えない。 -/
theorem record_silent (g0 a : ℝ) : goodness g0 a 1 = g0 := by
  unfold goodness
  have : g0 + (1 - g0) * (a + (1 - a) * 1) = 1 := by ring
  rw [this, div_one]

/-- G2'b: くつがえす力が強いほど、同じ善の記録から言える善性は弱くなる。 -/
theorem record_weaker (g0 a p p' : ℝ) (hg0 : 0 < g0) (hg1 : g0 ≤ 1) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hp : 0 ≤ p) (hpp : p ≤ p') : goodness g0 a p' ≤ goodness g0 a p := by
  unfold goodness
  have h1 : 0 ≤ (1 - g0) * (a + (1 - a) * p) :=
    mul_nonneg (by linarith) (add_nonneg ha0 (mul_nonneg (by linarith) hp))
  have h2 : (1 - g0) * (a + (1 - a) * p) ≤ (1 - g0) * (a + (1 - a) * p') := by
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    have := mul_le_mul_of_nonneg_left hpp (by linarith : (0:ℝ) ≤ 1 - a)
    linarith
  exact div_le_div_of_nonneg_left hg0.le (by linarith) (by linarith)

/-- G3d: 善性が疑われる(c < 1)と、公共事業への参加が減り、床での厚生は真に下がる。 -/
theorem floor_needs_goodness (b π c : ℝ) (hb : 0 < b) (hπ : π < 1) (hc : c < 1) :
    b * (π + (1 - π) * c) < b := by
  nlinarith [mul_pos hb (mul_pos (sub_pos.mpr hπ) (sub_pos.mpr hc))]

end GodTheory1
