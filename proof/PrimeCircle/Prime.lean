module

public import PrimeCircle.Endpoint

@[expose] public section

/-! # Remove the higher powers uniformly over polynomial heights -/
open Complex Finset Filter
open scoped Classical ArithmeticFunction.vonMangoldt
noncomputable section
namespace PrimeCircle
variable {N X : ℕ} [NeZero N] {C Q Y u : ℝ}

def letter (χ : DirichletCharacter ℂ N) (u : ℝ) (p : ℕ) :=
  χ p * (p:ℂ)^freq u
def marked (χ : DirichletCharacter ℂ N) (u : ℝ) (X : ℕ) :=
  ∑ p ∈ Icc 1 X with p.Prime, letter χ u p * (Real.log p:ℂ)

omit [NeZero N] in
lemma weight_le (χ : DirichletCharacter ℂ N) (u : ℝ) {n : ℕ} (hn : 0 < n) :
    ‖weight χ u n‖ ≤ Λ n := by
  have he : ‖(n:ℂ)^freq u‖ = 1 := by
    rw [← ofReal_natCast,norm_cpow_eq_rpow_re_of_pos (by positivity)]
    simp [freq]
  rw [weight,norm_mul,he,mul_one,norm_mul,norm_real,Real.norm_of_nonneg
    ArithmeticFunction.vonMangoldt_nonneg]
  exact mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg (χ.norm_le_one _)

omit [NeZero N] in
theorem powers (χ : DirichletCharacter ℂ N) (u : ℝ) (hX : 1 ≤ X) :
    ‖marked χ u X - (∑ n ∈ Icc 1 X, weight χ u n)‖ ≤
      2*Real.sqrt X*Real.log X := by
  have hx : (1:ℝ) ≤ X := by exact_mod_cast hX
  apply le_trans _ (Chebyshev.psi_sub_theta_le hx)
  rw [Chebyshev.psi,Chebyshev.theta,Nat.floor_natCast,
    show Ioc 0 X = Icc 1 X from rfl,marked,sum_filter,sum_filter,← sum_sub_distrib,← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro k hk
  by_cases hp : k.Prime
  · rw [ite_eq_left hp,ite_eq_left hp,letter,weight,ArithmeticFunction.vonMangoldt_apply_prime hp]
    rw [show χ k * (k:ℂ)^freq u * (Real.log k:ℂ) -
      χ k * (Real.log k:ℂ) * (k:ℂ)^freq u = 0 by ring,norm_zero,sub_self]
  rw [ite_eq_right hp,ite_eq_right hp,zero_sub,norm_neg,sub_zero]
  exact weight_le χ u (mem_Icc.mp hk).1

theorem prime_error (h : ZeroFree) (χ : DirichletCharacter ℂ N) (u : ℝ) (hX : 1 ≤ X) :
    ‖marked χ u X - delta χ * main u X‖ ≤
      constant * cost N u * ((X:ℝ)+1)^rate + 2*Real.sqrt X*Real.log X :=
  (norm_sub_le_norm_sub_add_norm_sub _ (∑ n ∈ Icc 1 X, weight χ u n) _).trans
    ((add_le_add (powers χ u hX) (explicit_sum χ u h hX)).trans_eq (add_comm ..))

def price (C : ℝ) := 3*C + 340
def threshold (C : ℝ) := 3*constant*price C + 18

theorem cost_le (hc : 0 ≤ C) (hy : 1 ≤ Y) (hl : 1 ≤ Real.log Y)
    (hn : (N:ℝ) ≤ Y^C) (hu : |u| ≤ Y^C) :
    cost N u ≤ price C * Real.log Y := by
  have hn' : 0 < N := NeZero.pos N
  have hy' := zero_lt_one.trans_le hy
  have hu' := Real.one_le_rpow hy hc
  have ht : ht u ≤ 2*Y^C := by unfold ht; linarith
  have h₀ := ht_pos u
  have he := Real.log_le_log (Nat.cast_pos.mpr hn') hn
  have he' := Real.log_le_log h₀ ht
  rw [Real.log_rpow hy'] at he
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hy'] at he'
  rw [cost,price,Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_pow]
  push_cast
  linarith only [he,he',hl,Real.log_le_self (by norm_num : (0:ℝ) ≤ 200),
    Real.log_le_self (by norm_num : (0:ℝ) ≤ 2)]

theorem cutoff_power (hl : 1 ≤ Real.log Y) (hq : Real.log Y ^ 44 ≤ Q) :
    (Real.log Y)^2 * Q^rate ≤ Q^((2:ℝ)/3) := by
  have hl' := zero_lt_one.trans_le hl
  have hq' := (pow_pos hl' 44).trans_le hq
  have he : (Real.log Y)^2 ≤ Q^((2:ℝ)/3-rate) := by
    apply le_trans _ (Real.rpow_le_rpow (pow_nonneg hl'.le 44) hq (by norm_num [rate]))
    rw [← Real.rpow_natCast_mul hl'.le,← Real.rpow_natCast (Real.log Y) 2]
    exact Real.rpow_le_rpow_of_exponent_le hl (by norm_num [rate])
  rw [Real.rpow_sub hq'] at he
  exact (le_div_iff₀ (by positivity)).mp he

lemma scale_le {x : ℝ} (hq : 1 ≤ Q) (hx : 1 ≤ x) (hx' : x ≤ 3*Q) :
    x^rate ≤ 3*Q^rate := by
  have hp := zero_lt_one.trans_le hq
  apply (Real.rpow_le_rpow (zero_le_one.trans hx) hx' rate_pos.le).trans
  rw [Real.mul_rpow (by norm_num) hp.le]
  exact mul_le_mul_of_nonneg_right (le_trans
    (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3) (show rate ≤ 1 by norm_num [rate]))
    (Real.rpow_one _).le) (by positivity)

theorem priced (h : ZeroFree) (hc : 0 ≤ C) (hy : 1 ≤ Y) (hl : 1 ≤ Real.log Y)
    (hq₁ : 1 ≤ Q) (hq' : Q ≤ Y)
    (hn : (N:ℝ) ≤ Y^C) (hu : |u| ≤ Y^C) (χ : DirichletCharacter ℂ N)
    (hX : 1 ≤ X) (hX' : (X:ℝ) ≤ 2*Q) :
    ‖marked χ u X - delta χ * main u X‖ ≤ threshold C * Real.log Y * Q^rate := by
  have hq₀ := zero_lt_one.trans_le hq₁
  have h₁ : 1 ≤ (X:ℝ) := by exact_mod_cast hX
  have hy₀ := zero_lt_one.trans_le hy
  have hx₀ := zero_lt_one.trans_le h₁
  have hcost := cost_pos N u
  have hconst := constant_pos
  have hp := cost_le hc hy hl hn hu
  have he := scale_le hq₁ (x:=(X:ℝ)+1) (by linarith) (by linarith)
  have hl₁ : Real.log X ≤ 3*Real.log Y := by
    have h₂ := Real.log_le_log hx₀ (show (X:ℝ) ≤ 2*Y by linarith)
    rw [Real.log_mul (by norm_num) hy₀.ne'] at h₂
    linarith [Real.log_le_self (by norm_num : (0:ℝ) ≤ 2)]
  have hs : Real.sqrt X ≤ 3*Q^rate := by
    rw [Real.sqrt_eq_rpow]
    exact (Real.rpow_le_rpow_of_exponent_le h₁ (by norm_num [rate] : (1:ℝ)/2 ≤ rate)).trans
      (scale_le hq₁ h₁ (by linarith))
  refine (prime_error h χ u hX).trans ?_
  have h₂ := mul_le_mul (mul_le_mul_of_nonneg_left hp hconst.le) he
    (by positivity) (mul_nonneg hconst.le (hcost.le.trans hp))
  have h₃ := mul_le_mul (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 2)) hl₁
    (Real.log_nonneg h₁) (by positivity)
  unfold threshold
  linarith only [h₂,h₃]

theorem uniform (h : ZeroFree) (hc : 0 ≤ C) (hy : 1 ≤ Y) (hl : 1 ≤ Real.log Y)
    (ht : threshold C ≤ Real.log Y) (hq : Real.log Y ^ 44 ≤ Q) (hq' : Q ≤ Y)
    (hn : (N:ℝ) ≤ Y^C) (hu : |u| ≤ Y^C) (χ : DirichletCharacter ℂ N)
    (hX : 1 ≤ X) (hX' : (X:ℝ) ≤ 2*Q) :
    ‖marked χ u X - delta χ * main u X‖ ≤ Q^((2:ℝ)/3) := by
  have hq₁ : 1 ≤ Q := (one_le_pow₀ hl).trans hq
  apply (priced h hc hy hl hq₁ hq' hn hu χ hX hX').trans
  apply le_trans _ (cutoff_power hl hq)
  rw [sq]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ht (zero_le_one.trans hl)) (by positivity)

end PrimeCircle
#print axioms PrimeCircle.uniform
