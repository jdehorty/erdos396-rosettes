module

public import PrimeCircle.Theta
public import Chowla.PrimeTwist.PrimeCount
public import Chowla.PrimeTwist.PartialSummation

@[expose] public section

/-! # Match the unweighted prime estimate consumed by the transfer -/
open Complex Finset Filter Chowla.PrimeTwist
open scoped Classical
noncomputable section
namespace PrimeCircle

variable {N : ℕ} [NeZero N] {Q n : ℝ}

lemma counts (hQ : 0 < Q) (hl : 1 ≤ Real.log Q) (hn : 0 ≤ n)
    (hc : Q / Real.log Q ≤ 8*n) :
    Q^((2:ℝ)/3) / Real.log Q ≤ 8*n^((2:ℝ)/3) := by
  have hl' := zero_lt_one.trans_le hl
  have h₁ := Real.rpow_le_rpow_of_exponent_le hl (show (2:ℝ)/3 ≤ 1 by norm_num)
  rw [Real.rpow_one] at h₁
  apply (div_le_div_of_nonneg_left (by positivity) (by positivity) h₁).trans
  rw [← Real.div_rpow hQ.le hl'.le]
  apply (Real.rpow_le_rpow (by positivity) hc (by norm_num : (0:ℝ) ≤ 2/3)).trans
  rw [Real.mul_rpow (by norm_num) hn]
  exact mul_le_mul_of_nonneg_right (le_trans
    (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 8) (by norm_num : (2:ℝ)/3 ≤ 1))
    (Real.rpow_one _).le) (by positivity)

def budget (χ : DirichletCharacter ℂ N) (u Q E : ℝ) :=
  (if χ = 1 then 6*Q/(1+|u|) else 0) + E * Q^((2:ℝ)/3)

theorem budget_le {E : ℝ} (hE : 0 ≤ E) (χ : DirichletCharacter ℂ N) (u : ℝ)
    (hQ : 0 < Q) (hl : 1 ≤ Real.log Q) (hn : 0 ≤ n) (hc : Q / Real.log Q ≤ 8*n) :
    2*budget χ u Q E / Real.log Q ≤
      (if χ = 1 then 96*n/(1+|u|) else 0) + (16*E)*n^((2:ℝ)/3) := by
  rw [budget,mul_add,add_div]
  apply add_le_add
  · split_ifs
    · rw [← mul_div_assoc,div_right_comm]
      apply div_le_div_of_nonneg_right _ (by positivity)
      rw [mul_div_assoc,mul_div_assoc]
      linarith only [hc]
    simp
  rw [mul_div_assoc]
  rw [mul_div_assoc]
  linarith only [mul_le_mul_of_nonneg_left (counts hQ hl hn hc) hE]

theorem bound_marked {E : ℝ} (χ : DirichletCharacter ℂ N) (u : ℝ) (hQ : 2 ≤ Q) {X : ℕ}
    (hx : 1 ≤ X) (hx' : (X:ℝ) ≤ 2*Q)
    (he : ‖marked χ u X - delta χ * main u X‖ ≤ E * Q^((2:ℝ)/3)) :
    ‖marked χ u X‖ ≤ budget χ u Q E := by
  have hX : (0:ℝ) < X := by exact_mod_cast hx
  apply (norm_le_norm_sub_add _ (delta χ * main u X)).trans
  rw [budget,add_comm _ (E * Q^((2:ℝ)/3))]
  apply add_le_add he
  rw [delta]
  split
  · rw [one_mul]
    exact (main_size u hX).trans (div_le_div_of_nonneg_right (by linarith) (by positivity))
  simp

theorem remove_log {E : ℝ} (χ : DirichletCharacter ℂ N) (u : ℝ) (hQ : 2 ≤ Q)
    (hh : ∀ X : ℕ, 1 ≤ X → (X:ℝ) ≤ 2*Q → ‖marked χ u X‖ ≤ budget χ u Q E) :
    ‖∑ p ∈ dyadicPrimes Q, letter χ u p‖ ≤ 2 * budget χ u Q E / Real.log Q := by
  let a := ⌈Q⌉₊
  let b := ⌈2*Q⌉₊ - 1
  have hQ₀ : 0 < Q := by linarith
  have ha : 2 ≤ a := by exact_mod_cast hQ.trans (Nat.le_ceil Q)
  have h₂ : a < ⌈2*Q⌉₊ :=
    Nat.lt_ceil.mpr (by unfold a; linarith [Nat.ceil_lt_add_one hQ₀.le])
  have hab : a ≤ b := by unfold b; omega
  have hb : (b:ℝ) ≤ 2*Q := (Nat.lt_ceil.mp (show b < ⌈2*Q⌉₊ by unfold b; omega)).le
  have he : dyadicPrimes Q = (Icc a b).filter Nat.Prime := by
    have ht : b+1 = ⌈2*Q⌉₊ := Nat.sub_add_cancel (by omega)
    have he : Ico a ⌈2*Q⌉₊ = Icc a b := by
      rw [← ht]
      ext k; simp
    exact congrArg (Finset.filter Nat.Prime) he
  rw [he]
  have hsum : ∀ n : ℕ, a ≤ n → n ≤ b →
      ‖∑ p ∈ Icc a n with p.Prime, letter χ u p * (Real.log p:ℂ)‖ ≤ 2*budget χ u Q E := by
    intro n han hnb
    apply norm_prime_sum_interval (fun p => letter χ u p * (Real.log p:ℂ)) ha han
    exact fun x hx hxn => hh x hx ((Nat.cast_le.mpr (hxn.trans hnb)).trans hb)
  refine (norm_prime_sum_of_log (letter χ u) ha hab hsum).trans ?_
  have hn : 0 ≤ budget χ u Q E := (norm_nonneg _).trans
    (hh 1 le_rfl (by simp; linarith))
  exact div_le_div_of_nonneg_left (by positivity)
    (Real.log_pos (by linarith : 1 < Q)) (Real.log_le_log hQ₀ (Nat.le_ceil Q))

theorem control (h : ZeroFree) : Chowla.PrimeControl := by
  refine ⟨theta h,?_⟩
  intro C hc
  obtain ⟨Q₀,h₀⟩ := eventually_atTop.1 (dyadic_lower_of_theta (theta h))
  filter_upwards [eventually_ge_atTop 1, Real.tendsto_log_atTop.eventually_ge_atTop 2,
    Real.tendsto_log_atTop.eventually_ge_atTop Q₀,
    Real.tendsto_log_atTop.eventually_ge_atTop (Real.exp 1),
    Real.tendsto_log_atTop.eventually_ge_atTop (threshold C)] with Y hy hl hq₀ hq₁ ht
  intro Q hq hq' N inst hn χ u hu
  have hl' : 1 ≤ Real.log Y := by linarith
  have hyl : Real.log Y ≤ Q := by
    exact le_trans (by simpa using pow_le_pow_right₀ hl' (show 1 ≤ 44 by decide)) hq
  have hQ := hl.trans hyl
  have he : 1 ≤ Real.log Q := Real.le_log_iff_exp_le (by linarith : 0 < Q) |>.mpr (hq₁.trans hyl)
  have hh : ∀ X : ℕ, 1 ≤ X → (X:ℝ) ≤ 2*Q → ‖marked χ u X‖ ≤ budget χ u Q 1 :=
    fun _ hx hx' => bound_marked χ u hQ hx hx' (by simpa using uniform h hc hy hl' ht hq hq' hn hu χ hx hx')
  apply (remove_log χ u hQ hh).trans
  apply (budget_le zero_le_one χ u (by linarith) he (by positivity) (h₀ Q (hq₀.trans hyl))).trans
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))

end PrimeCircle
#print axioms PrimeCircle.control
