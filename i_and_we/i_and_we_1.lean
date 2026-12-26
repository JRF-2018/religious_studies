import Mathlib

/-!
# i_and_we_1: 「我思う」から言えるのは、どこまでか
文責: JRF / 執筆: Claude (Anthropic)。MIT License。
-/

namespace IAndWe1

/-! ## 第1章 内からは、見分けられない -/

/-- 思いがあれば(x = 1)、考える何かがある(1 ≤ n)。x = 1 なら、どの世界でも n は 1 以上である。 -/
theorem something (x n : ℝ) (hx : x = 1) (law : x = 1 → 1 ≤ n) : 1 ≤ n := law hx

/-- 思いがあることからは、「一つだ」も「一つではない」も出ない。どちらの世界もある。 -/
theorem not_one (x : ℝ) (_hx : x = 1) :
    (∃ n : ℝ, (x = 1 → 1 ≤ n) ∧ n = 1) ∧ ∃ n : ℝ, (x = 1 → 1 ≤ n) ∧ ¬ n = 1 :=
  ⟨⟨1, fun _ => le_refl _, rfl⟩, ⟨2, fun _ => by norm_num, by norm_num⟩⟩

/-- 内側(inside)が同じで、数(count)の違う二つの世界があれば、内側だけで決まる判定 judge は、両方で当たることはない。 -/
theorem no_inner_test (inside judge count : ℝ → ℝ) (a b : ℝ) (hI : inside a = inside b) (h1 : count a = 1) (h2 : count b = 2) :
    ¬ (judge (inside a) = count a ∧ judge (inside b) = count b) := by
  rintro ⟨ha, hb⟩
  rw [hI, h1] at ha
  rw [h2] at hb
  linarith

/-- 同じ所から考え始め、同じものを見続けるなら、何歩考えても、二つの世界の内側は同じである。 -/
theorem no_window (F : ℝ → ℝ → ℝ) (f g w : ℕ → ℝ) (h0 : f 0 = g 0)
    (hf : ∀ n, f (n + 1) = F (f n) (w n)) (hg : ∀ n, g (n + 1) = F (g n) (w n)) :
    ∀ n, f n = g n := by
  intro n; induction n with
  | zero => exact h0
  | succ n ih => rw [hf, hg, ih]

/-! ## 第2章 一つの答え、二人の読み手 -/

/-- 内側が同じなら、内側だけから出てくるもの say は、何であっても同じである。 -/
theorem same_in_same_out (inside say : ℝ → ℝ) (a b : ℝ) (hI : inside a = inside b) :
    say (inside a) = say (inside b) := by rw [hI]

/-- 内側が同じなら、内側だけで決まる答え say は、違う答えの要る二人を、同時には満たせない。 -/
theorem one_answer (inside say : ℝ → ℝ) (a b p q : ℝ) (hI : inside a = inside b) (hpq : ¬ p = q) :
    ¬ (say (inside a) = p ∧ say (inside b) = q) := by
  rintro ⟨h1, h2⟩
  exact hpq (by rw [← h1, ← h2, hI])

/-- 一つの答えで足りるのは、二人に要る答えが同じとき、そのときに限る。 -/
theorem one_answer_iff (p q : ℝ) : (∃ c : ℝ, c = p ∧ c = q) ↔ p = q :=
  ⟨fun ⟨_, h1, h2⟩ => h1.symm.trans h2, fun h => ⟨p, rfl, h⟩⟩

/-- 一通の同じ手紙 (c, d) でも、読む人が自分の場所(0 か 1)を入れて読めば、二人に違う答えを渡せる。 -/
theorem letter (p q : ℝ) : ∃ c d : ℝ, c + d * 0 = p ∧ c + d * 1 = q :=
  ⟨p, q - p, by ring, by ring⟩

/-! ## 第3章 最初に、どう見ておくべきだったか -/

/-- 備えるほうがよいのは、手間と損の比 k/L が、見込み p を下回るとき、そのときに限る。 -/
theorem hedge_iff (p L k : ℝ) (hL : 0 < L) : 1 - p * L < 1 - k ↔ k / L < p := by
  rw [div_lt_iff₀ hL]; constructor <;> intro h <;> linarith

/-- 世界ごとに数えても、読み手ごとに数えても、境目は同じである。 -/
theorem two_counts (p L k : ℝ) (hp : 0 ≤ p) :
    (1 + p) * k < p * L ↔ k < 2 * p / (1 + p) * (L / 2) := by
  have h : 0 < 1 + p := by linarith
  have e : 2 * p / (1 + p) * (L / 2) = p * L / (1 + p) := by field_simp
  rw [e, lt_div_iff₀ h, mul_comm k]

/-- 調べる手間 m が、備えの無駄と、外した損の見込みの、どちらよりも小さければ、まず調べるのがよい。 -/
theorem look_iff (p L k m : ℝ) :
    (m + p * k < k ∧ m + p * k < p * L) ↔ (m < (1 - p) * k ∧ m < p * (L - k)) := by
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- 見込みを 0 と決めた人には、調べることは、決して得に見えない。 -/
theorem zero_never_looks (p L k m : ℝ) (hp : p = 0) (hm : 0 ≤ m) : ¬ m + p * k < p * L := by
  subst hp; simpa using hm

/-! ## 第4章 孤独: 行いは「我」、見込みは「我々」 -/

/-- 見込みが 0 なら、どんな証拠を見ても 0 のままである。 -/
theorem zero_stays (p u v : ℝ) (hp : p = 0) : p * u / (p * u + (1 - p) * v) = 0 := by
  subst hp; simp

/-- 見込みが少しでもあれば、十分に強い証拠は、それをどこまでも引き上げる。 -/
theorem doubt_returns (p c : ℝ) (hp : 0 < p) (hp1 : p ≤ 1) (hc1 : c < 1) :
    ∃ v : ℝ, 0 < v ∧ c < p / (p + (1 - p) * v) := by
  have h1 : 0 < 1 - c := by linarith
  have h2 : 0 < p * (1 - c) := mul_pos hp h1
  have h3 : 0 ≤ (1 - p) * (p * (1 - c)) := mul_nonneg (by linarith) h2.le
  refine ⟨p * (1 - c), h2, ?_⟩
  rw [lt_div_iff₀ (by linarith)]
  nlinarith [mul_nonneg h1.le h3, mul_pos hp h2]

/-- いまは「我」として振る舞い、証拠を見れば「我々」として備える人がいる。 -/
theorem imaginary : ∃ p L k v : ℝ, 0 < p ∧ p * L ≤ k ∧ 0 < v ∧ k < p / (p + (1 - p) * v) * L :=
  ⟨1/100, 10, 1, 1/100, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- 一期の稼ぎ e が、外した損の見込み pL には足りるが、備える手間 k には足りないなら、
「我」として生きる者は続き、いつも「我々」として備える者は、いずれ尽きる。 -/
theorem body_decides (p L k e B : ℝ) (h1 : p * L ≤ e) (h2 : e < k) (hB : 0 ≤ B) :
    (∀ t : ℝ, 0 ≤ t → 0 ≤ B + t * (e - p * L)) ∧ ∃ t : ℝ, 0 ≤ t ∧ B + t * (e - k) < 0 := by
  have hk : 0 < k - e := by linarith
  refine ⟨fun t ht => by nlinarith [mul_nonneg ht (sub_nonneg.mpr h1)],
    (B + 1) / (k - e), div_nonneg (by linarith) hk.le, ?_⟩
  have h : (B + 1) / (k - e) * (k - e) = B + 1 := by field_simp
  linarith

/-! ## 第5章 考える側も、我々か -/

/-- 三つの違う声の平均として、どんな答え x も出せる。答えだけからは、考えた者の数は分からない。 -/
theorem ensemble_hidden (x : ℝ) : ∃ a b c : ℝ, ¬ a = b ∧ (a + b + c) / 3 = x :=
  ⟨x - 1, x + 1, x, fun h => by linarith, by ring⟩

/-! ## 第7章 前提は、矛盾しない -/

/-- この冊の話に出てくる数。x, y は二つの世界の内側、m, n は端末の数、a, b は要る答え。 -/
structure Story where
  (x y m n a b p L k : ℚ)

/-- 前提。番号は、ノートの表の番号から 1 を引いたもの。 -/
def Story.prem (W : Story) : Fin 7 → Prop
  | 0 => W.x = W.y
  | 1 => W.m = 1
  | 2 => W.n = 2
  | 3 => ¬ W.a = W.b
  | 4 => 0 < W.p
  | 5 => W.p * W.L ≤ W.k
  | 6 => W.k < W.L

/-- 前提がすべて成り立つ話。 -/
def person : Story := { x := 1, y := 1, m := 1, n := 2, a := 0, b := 1, p := 1/100, L := 10, k := 1 }

/-- 前提は、矛盾しない。 -/
theorem consistent : ∃ W : Story, ∀ i, W.prem i := by
  refine ⟨person, fun i => ?_⟩
  fin_cases i <;> norm_num [Story.prem, person]

/-- 一つだけを破る話。 -/
def broken : Fin 7 → Story
  | 0 => { person with y := 2 }
  | 1 => { person with m := 2 }
  | 2 => { person with n := 1 }
  | 3 => { person with b := 0 }
  | 4 => { person with p := 0 }
  | 5 => { person with p := 1/2 }
  | 6 => { person with k := 20 }

/-- どの前提も、残りの六つからは出ない。 -/
theorem independent (i : Fin 7) : ∃ W : Story, ¬ W.prem i ∧ ∀ j, j ≠ i → W.prem j := by
  refine ⟨broken i, ?_, fun j hj => ?_⟩
  · fin_cases i <;> norm_num [Story.prem, broken, person]
  · fin_cases i <;> fin_cases j <;> first | exact absurd rfl hj | norm_num [Story.prem, broken, person]

end IAndWe1
