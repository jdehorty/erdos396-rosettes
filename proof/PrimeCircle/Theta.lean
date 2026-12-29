module

public import PrimeCircle.Prime
public import Chowla.Ladder.Theta

@[expose] public section

/-! # The untwisted pole recovers the prime count -/
open Complex Filter Finset
noncomputable section
namespace PrimeCircle

lemma principal (X : ℕ) :
    marked (1:DirichletCharacter ℂ 1) 0 X = (Chebyshev.theta X:ℂ) := by
  rw [marked,Chebyshev.theta,Nat.floor_natCast,ofReal_sum]
  refine sum_congr rfl fun p _ => ?_
  have hp : (p:ZMod 1) = 1 := Subsingleton.elim .. 
  simp only [letter,hp,map_one,freq,ofReal_zero,zero_mul,cpow_zero,one_mul]

theorem small_log (k : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∀ᶠ x : ℝ in atTop, a*(Real.log x)^k ≤ x^b := by
  have h := (isLittleO_log_rpow_rpow_atTop (k:ℝ) hb).bound (inv_pos.mpr ha)
  filter_upwards [h,eventually_ge_atTop 1] with x hx hx₁
  have hx' := zero_lt_one.trans_le hx₁
  have hl := Real.log_nonneg hx₁
  rw [Real.rpow_natCast,Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)] at hx
  rw [← le_inv_mul_iff₀ ha]
  exact hx

theorem unweighted (h : ZeroFree) :
    ∀ᶠ x : ℝ in atTop, |Chebyshev.theta x-x| ≤ x^((2:ℝ)/3) + 2 := by
  filter_upwards [eventually_ge_atTop 1,Real.tendsto_log_atTop.eventually_ge_atTop 1,
    Real.tendsto_log_atTop.eventually_ge_atTop (threshold 0),
    small_log 44 zero_lt_one zero_lt_one] with x hx hl ht hq
  rw [one_mul,Real.rpow_one] at hq
  have hx' := zero_lt_one.trans_le hx
  have hu := uniform h (le_refl 0) hx hl ht hq le_rfl (N:=1) (by simp) (u:=0)
    (by simp) (1:DirichletCharacter ℂ 1) (Nat.le_floor (by simpa using hx : ((1:ℕ):ℝ) ≤ x)) (Nat.floor_le hx'.le |>.trans
      (by linarith))
  rw [principal,delta,ite_eq_left rfl,one_mul,main_zero] at hu
  have he : |Chebyshev.theta (⌊x⌋₊:ℝ) - ((⌊x⌋₊:ℝ)-1/2)| ≤ x^((2:ℝ)/3) := by
    rw [← Real.norm_eq_abs,← Complex.norm_real]
    push_cast
    exact hu
  rw [Chebyshev.theta_eq_theta_coe_floor x]
  obtain ⟨he₁,he₂⟩ := abs_le.mp he
  rw [abs_le]
  constructor <;> linarith [Nat.floor_le hx'.le,Nat.lt_floor_add_one x]

theorem theta (h : ZeroFree) : Chowla.Ladder.Theta := by
  filter_upwards [unweighted h,small_log 2 (by norm_num : (0:ℝ) < 3)
    (by norm_num : (0:ℝ) < 1/3),eventually_gt_atTop 1] with x hh he hx
  have hx' := zero_lt_one.trans hx
  have hlog := Real.log_pos hx
  have h₁ := Real.one_le_rpow hx.le (by norm_num : (0:ℝ) ≤ 2/3)
  apply hh.trans
  rw [le_div_iff₀ (by positivity)]
  have e : x^((2:ℝ)/3)*x^((1:ℝ)/3) = x := by rw [← Real.rpow_add hx']; norm_num
  linarith only [e,mul_le_mul_of_nonneg_right h₁ (sq_nonneg (Real.log x)),
    mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ x^((2:ℝ)/3))]

end PrimeCircle
#print axioms PrimeCircle.theta
