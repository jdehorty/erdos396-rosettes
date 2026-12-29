import GapStrip

/-! ### Score -/
section
open Finset Filter Real RosetteSieve RosetteSieve.Twin Core396
open scoped Classical Topology
noncomputable section
namespace ShiftOne
def score (X p : ℕ) : ℝ := log p / log ((X:ℝ)+1)

lemma score_range {X p : ℕ} (hx : 0 < X) (hp : p ∈ large X) :
    1/2 ≤ score X p ∧ score X p ≤ 1 := by
  obtain ⟨hi,hpr,hs⟩ := mem_filter.mp hp
  have h1 : (X:ℝ)+1 ≤ (p:ℝ)^2 := by exact_mod_cast (show X+1 ≤ p^2 from hs)
  have h2 : (p:ℝ) ≤ X+1 := by exact_mod_cast (mem_Icc.mp hi).2
  have hp0 := hpr.pos
  have hl := log_pos (show 1 < (X:ℝ)+1 by simpa using hx)
  have ht := log_le_log (by positivity) h1
  rw [Real.log_pow] at ht
  norm_num at ht
  unfold score
  exact ⟨(le_div_iff₀ hl).2 (by linarith),
    (div_le_iff₀ hl).2 (by rw [one_mul]; exact log_le_log (by positivity) h2)⟩

def joint (X : ℕ) (v : ℕ × ℕ) := score X v.1 * score X v.2

lemma joint_range {X : ℕ} (hx : 0 < X) {v : ℕ × ℕ} (hv : v ∈ large X ×ˢ large X) :
    1/4 ≤ joint X v ∧ joint X v ≤ 1 := by
  obtain ⟨ha,hb⟩ := mem_product.mp hv
  obtain ⟨h,l⟩ := score_range hx ha
  obtain ⟨g,k⟩ := score_range hx hb
  unfold joint
  constructor
  · convert mul_le_mul h g (by norm_num) (by linarith) using 1
    norm_num
  · simpa using mul_le_mul l k (by linarith) (by norm_num)

def wave : ℕ → Polynomial ℝ
  | 0 => Polynomial.C (5/3) - Polynomial.C (8/3) * Polynomial.X
  | n+1 => Polynomial.C 2 * (wave n)^2 - 1

lemma wave_bound (n : ℕ) {z : ℝ} (hz : 1/4 ≤ z ∧ z ≤ 1) :
    |(wave n).eval z| ≤ 1 := by
  induction n with
  | zero =>
    simp only [wave, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_mul,
      Polynomial.eval_X]
    rw [abs_le]; constructor <;> linarith [hz.1,hz.2]
  | succ n ih =>
    simp only [wave, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_one]
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg ((wave n).eval z), (abs_le.mp ih).1, (abs_le.mp ih).2]
end ShiftOne
end
end

/-! ### Wave -/
section
open Finset Filter Real RosetteSieve RosetteSieve.Twin Core396
open scoped Classical Topology
noncomputable section
namespace ShiftOne
lemma wave_zero (n : ℕ) :
    (wave n).eval 0 = ((3:ℝ)^(2^n) + ((3:ℝ)^(2^n))⁻¹) / 2 := by
  induction n with
  | zero => norm_num [wave]
  | succ n ih =>
    simp only [wave, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_one, ih, pow_succ (2:ℕ) n, pow_mul, ← inv_pow]
    have h : (3:ℝ)^(2^n) * ((3:ℝ)⁻¹)^(2^n) = 1 := by rw [← mul_pow]; norm_num
    linarith

def toll (n : ℕ) := ((wave n).eval 0)⁻¹ ^ 2
def windowPoly (n : ℕ) := (1 : Polynomial ℝ) - Polynomial.C (toll n) * (wave n)^2

lemma window_zero (n : ℕ) : (windowPoly n).coeff 0 = 0 := by
  have hp : 0 < (wave n).eval 0 := by rw [wave_zero]; positivity
  rw [Polynomial.coeff_zero_eq_eval_zero]
  simp [windowPoly,toll, hp.ne']

lemma window_error (n : ℕ) {z : ℝ} (hz : 1/4 ≤ z ∧ z ≤ 1) :
    0 ≤ 1-(windowPoly n).eval z ∧ 1-(windowPoly n).eval z ≤ toll n := by
  have h := wave_bound n hz
  have ht : 0 ≤ toll n := sq_nonneg _
  simp only [windowPoly,Polynomial.eval_sub,Polynomial.eval_one,Polynomial.eval_mul,
    Polynomial.eval_C,Polynomial.eval_pow,sub_sub_cancel]
  exact ⟨by positivity,mul_le_of_le_one_right ht (by
    rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) h)⟩

lemma toll_zero : Tendsto toll atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (wave n).eval 0) atTop atTop := by
    apply tendsto_atTop_mono (f:=fun n : ℕ => (3:ℝ)^(2^n)/2)
    · intro n; rw [wave_zero]; gcongr; simp
    · exact ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<3)).comp
        (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ)<2))).atTop_div_const (by norm_num)
  unfold toll; simpa using (h.inv_tendsto_atTop.pow 2)
end ShiftOne
end
end

/-! ### Center -/
section
open Finset Filter Real RosetteSieve RosetteSieve.Twin Core396
open scoped Classical Topology
noncomputable section
namespace ShiftOne
def freq (X p : ℕ) : ℝ := (↑(X/p) : ℝ) / X
def refWeight (X : ℕ) (v : ℕ × ℕ) := freq X v.1 * freq X v.2
def baseline (X : ℕ) (f : ℝ → ℝ) :=
  ∑ v ∈ Pair.vetoes X ×ˢ Pair.vetoes X, refWeight X v * f (joint X v)

def bias (X q r : ℕ) (f : ℝ → ℝ) :=
  (∑ v ∈ remote X q r, f (joint X v)) - (cap X q r : ℝ)*baseline X f

lemma base_power (X k : ℕ) :
    baseline X (fun z => z^k) =
    (∑ p ∈ Pair.vetoes X, freq X p * (score X p)^k)^2 := by
  rw [baseline,sum_product,sq,sum_mul]
  apply sum_congr rfl; intro p _
  rw [mul_sum]
  apply sum_congr rfl; intro s _
  simp only [refWeight,joint,mul_pow]
  ring

lemma base_one (X : ℕ) :
    baseline X (fun _ => 1) = (Pair.B X/(X:ℝ))^2 := by
  simpa [freq, Pair.B, sum_div] using base_power X 0

lemma base_le {X : ℕ} (hx : 0 < X) : (Pair.B X/(X:ℝ))^2 ≤ 1 := by
  have hr : 0 ≤ rho 2 X := div_nonneg (sum_nonneg fun _ _ => by
    unfold smooth; split <;> simp) (by positivity)
  have hb : 0 ≤ Pair.B X := sum_nonneg fun _ _ => Nat.cast_nonneg _
  apply pow_le_one₀ (by positivity)
  rw [div_le_iff₀ (by positivity : 0 < (X:ℝ))]
  linarith [Pair.rho_mul hx,mul_nonneg hr (Nat.cast_nonneg (α:=ℝ) X)]

lemma ref_range {X : ℕ} (hx : 0 < X) {v : ℕ × ℕ} (hv : v ∈ Pair.vetoes X ×ˢ Pair.vetoes X) :
    1/4 ≤ joint X v ∧ joint X v ≤ 1 := by
  have hs : Pair.vetoes X ⊆ large X := by
    intro p hp
    obtain ⟨hi,h⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨Icc_subset_Icc_right (Nat.le_succ X) hi,h⟩
  exact joint_range hx (mem_product.mpr ⟨hs (mem_product.mp hv).1,hs (mem_product.mp hv).2⟩)

lemma base_error {X : ℕ} (hx : 0 < X) (n : ℕ) :
    0 ≤ (Pair.B X/(X:ℝ))^2 - baseline X (fun z => (windowPoly n).eval z) ∧
    (Pair.B X/(X:ℝ))^2 - baseline X (fun z => (windowPoly n).eval z) ≤ toll n := by
  rw [← base_one]
  have hu := base_le hx
  rw [← base_one] at hu
  have ht : 0 ≤ toll n := sq_nonneg _
  refine ⟨?_, le_trans ?_ (mul_le_of_le_one_left ht hu)⟩
  · unfold baseline
    rw [← sum_sub_distrib]
    apply sum_nonneg; intro v hv
    rw [← mul_sub]
    exact mul_nonneg (by unfold refWeight freq; positivity) (window_error n (ref_range hx hv)).1
  · unfold baseline
    rw [← sum_sub_distrib,sum_mul]
    apply sum_le_sum; intro v hv
    rw [← mul_sub,mul_one]
    exact mul_le_mul_of_nonneg_left (window_error n (ref_range hx hv)).2
      (by unfold refWeight freq; positivity)
end ShiftOne
end
end

/-! ### Row -/
section
open Finset Filter Real RosetteSieve RosetteSieve.Twin Core396
open scoped Classical Topology
noncomputable section
namespace ShiftOne
lemma card_remote {X q r : ℕ} (he : q ≠ r) (ha : q^2 ≤ X) (hb : r^2 ≤ X) :
    #(remote X q r) ≤ cap X q r := by
  apply (card_filter_le _ _).trans
  rw [← seats_eq he ha hb]
  apply card_image_le.trans
  apply (card_filter_le _ _).trans
  simp

lemma row_error {X q r : ℕ} (hx : 0 < X) (he : q ≠ r) (ha : q^2 ≤ X) (hb : r^2 ≤ X)
    (n : ℕ) :
    |((#(remote X q r):ℝ) - (cap X q r:ℝ)*(Pair.B X/(X:ℝ))^2) -
       bias X q r (fun z => (windowPoly n).eval z)| ≤ toll n * cap X q r := by
  have ht : 0 ≤ toll n := sq_nonneg _
  have hj {v} (hv : v ∈ remote X q r) :=
    window_error n (joint_range hx (mem_filter.mp (mem_filter.mp hv).1).1)
  have h₁ : 0 ≤ ∑ v ∈ remote X q r, (1-(windowPoly n).eval (joint X v)) :=
    sum_nonneg fun _ hv => (hj hv).1
  have h₂ : (∑ v ∈ remote X q r, (1-(windowPoly n).eval (joint X v))) ≤
      (cap X q r:ℝ) * toll n := by
    apply (sum_le_sum (fun v hv => (hj hv).2)).trans
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_remote he ha hb)) ht
  simp only [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one] at h₁ h₂
  have hc := Nat.cast_nonneg (α:=ℝ) (cap X q r)
  unfold bias
  rw [abs_le]
  constructor <;> linarith [mul_nonneg hc (base_error hx n).1,
    mul_le_mul_of_nonneg_left (base_error hx n).2 hc]

def volume (P : Finset ℕ) := outside P fun q r => 1 / (↑(max q r) : ℝ)

lemma cap_le (X q r : ℕ) : (cap X q r:ℝ) ≤ 1 / (↑(max q r) : ℝ) * X := by
  rw [one_div,inv_mul_eq_div]
  apply le_trans _ Nat.cast_div_le
  rw [Nat.cast_le]
  rcases le_total q r with h|h
  · rw [max_eq_right h]; exact min_le_right .. 
  · rw [max_eq_left h]; exact min_le_left ..

def weighted (X : ℕ) (P : Finset ℕ) (n : ℕ) :=
  outside P fun q r => bias X q r (fun z => (windowPoly n).eval z)

theorem pool_error {X : ℕ} (hx : 0 < X) {P : Finset ℕ} (hp : ∀ q ∈ P, q^2 ≤ X) (n : ℕ) :
    |farExcess X P - weighted X P n| ≤ toll n * volume P * X := by
  simp only [farExcess,weighted,volume,outside,← sum_sub_distrib,mul_sum,sum_mul]
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum; intro q hq
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum; intro r hr
  obtain ⟨he,hr⟩ := mem_erase.mp hr
  rw [mul_assoc]
  exact (row_error hx he.symm (hp q hq) (hp r hr) n).trans
    (mul_le_mul_of_nonneg_left (cap_le X q r) (sq_nonneg _))
end ShiftOne
end
end

/-! ### Power -/
section
open Finset Filter Real RosetteSieve RosetteSieve.Twin Core396
open scoped Classical Topology
noncomputable section
namespace ShiftOne
def discrepancy (X q r k : ℕ) :=
  (∑ v ∈ remote X q r, (joint X v)^k) -
    (cap X q r : ℝ) * (∑ p ∈ Pair.vetoes X, freq X p * (score X p)^k)^2

def orders (n : ℕ) := (range ((windowPoly n).natDegree + 1)).erase 0

lemma expand_window (n : ℕ) (z : ℝ) :
    (windowPoly n).eval z = ∑ k ∈ orders n, (windowPoly n).coeff k * z^k := by
  have h := congrArg (Polynomial.eval z) (windowPoly n).as_sum_range_C_mul_X_pow
  rw [Polynomial.eval_finsetSum] at h
  simp only [Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_C] at h
  rw [h,orders,sum_erase_eq_sub (mem_range.mpr (Nat.succ_pos _)),window_zero]
  ring

lemma expand_bias (X q r n : ℕ) :
    bias X q r (fun z => (windowPoly n).eval z) =
    ∑ k ∈ orders n, (windowPoly n).coeff k * discrepancy X q r k := by
  simp only [bias,discrepancy,← base_power,baseline,expand_window,mul_sum,mul_sub,sum_sub_distrib]
  congr 1
  · rw [sum_comm]
  · rw [sum_comm]
    apply sum_congr rfl; intro k _
    apply sum_congr rfl; intro v _
    ring

def series (X : ℕ) (P : Finset ℕ) (n : ℕ) :=
  ∑ k ∈ orders n, (windowPoly n).coeff k * outside P (fun q r => discrepancy X q r k)

lemma weighted_eq (X : ℕ) (P : Finset ℕ) (n : ℕ) : weighted X P n = series X P n := by
  simp only [weighted,series,outside,expand_bias,mul_sum]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl; intro q _
  rw [sum_comm]
end ShiftOne
end
end

/-! ### Transfer -/
section
open Finset Filter Real RosetteSieve RosetteSieve.Twin Core396
open scoped Classical Topology
noncomputable section
namespace ShiftOne
theorem series_error (P : Finset ℕ) :
    ∀ᶠ X in atTop, ∀ n : ℕ,
      |farExcess X P - series X P n| ≤ toll n * volume P * X := by
  filter_upwards [eventually_gt_atTop 0,
    (eventually_all_finset P).mpr (fun q _ => eventually_ge_atTop (q^2))] with X hx hp n
  rw [← weighted_eq]
  exact pool_error hx hp n

lemma choose_order (P : Finset ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ n : ℕ, toll n * volume P ≤ η := by
  have h : Tendsto (fun n => toll n * volume P) atTop (𝓝 0) := by
    simpa using toll_zero.mul_const (volume P)
  exact (h.eventually (ge_mem_nhds hη)).exists

def MomentUpper : Prop := ∀ A B : ℕ, 0 < A → ∀ R δ : ℝ, 0 < δ →
  ∃ P : Finset ℕ, R < massP P ∧ (∀ q ∈ P, q.Prime ∧ B < q) ∧
    (∀ q ∈ P, ∀ r ∈ P, q%A=r%A) ∧ ∃ n : ℕ,
    toll n * volume P ≤ δ/2 * (massP P)^2 ∧
    ∀ᶠ X : ℕ in atTop, series X P n ≤ δ/2 * (massP P)^2 * X

theorem moment_iff : Fixed {1} 2 ↔ MomentUpper := by
  rw [far_iff]
  constructor
  · intro h A B ha R δ hd
    obtain ⟨P,hm,hp,hr,hx⟩ := h A B ha (max R 0) (δ/4) (by positivity)
    have hM : 0 < massP P := (le_max_right ..).trans_lt hm
    obtain ⟨n,hn⟩ := choose_order P (by positivity : 0 < δ/4 * (massP P)^2)
    refine ⟨P,(le_max_left ..).trans_lt hm,hp,hr,n,by
      linarith [mul_pos hd (sq_pos_of_pos hM)],?_⟩
    filter_upwards [hx,series_error P] with X hX h
    linarith [(abs_le.mp (h n)).1,mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg (α:=ℝ) X)]
  · intro h A B ha R δ hd
    obtain ⟨P,hm,hp,hr,n,hn,hx⟩ := h A B ha R δ hd
    refine ⟨P,hm,hp,hr,?_⟩
    filter_upwards [hx,series_error P] with X hX h
    linarith [(abs_le.mp (h n)).2,mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg (α:=ℝ) X)]
end ShiftOne
end
end

/-! ### Sufficient -/
section
open Finset Filter Real RosetteSieve RosetteSieve.Twin Core396
open scoped Classical Topology
noncomputable section
namespace ShiftOne
def EqualPowers : Prop := ∀ q r : ℕ, q.Prime → r.Prime → q ≠ r →
  ∀ k : ℕ, 0 < k → Small (fun X => discrepancy X q r k)

lemma series_small (h : EqualPowers) {P : Finset ℕ} (hp : ∀ q ∈ P, q.Prime) (n : ℕ) :
    Small (fun X => series X P n) := by
  unfold series
  apply finite_small
  intro k hk
  have hs : Small (fun X => outside P fun q r => discrepancy X q r k) := by
    unfold outside
    apply finite_small
    intro q hq
    apply finite_small
    intro r hr
    obtain ⟨he,hr⟩ := mem_erase.mp hr
    exact h q r (hp q hq) (hp r hr) he.symm k (Nat.pos_of_ne_zero (mem_erase.mp hk).1)
  rw [Twin.small_iff] at hs ⊢
  simp_rw [mul_div_assoc]
  simpa using hs.const_mul ((windowPoly n).coeff k)

theorem fixed_of_equalPowers (h : EqualPowers) : Fixed {1} 2 := by
  rw [moment_iff]
  intro A B ha R δ hd
  obtain ⟨P,hm,hp,hr⟩ := reservoir A B ha (max R 0)
  have hM : 0 < massP P := (le_max_right ..).trans_lt hm
  have heta : 0 < δ/2 * (massP P)^2 := by positivity
  obtain ⟨n,hn⟩ := choose_order P heta
  refine ⟨P,(le_max_left ..).trans_lt hm,hp,hr,n,hn,?_⟩
  filter_upwards [series_small h (fun q hq => (hp q hq).1) n _ heta] with X hX
  exact (le_abs_self _).trans hX

#print axioms series_error
#print axioms moment_iff
#print axioms fixed_of_equalPowers
end ShiftOne
end
end
