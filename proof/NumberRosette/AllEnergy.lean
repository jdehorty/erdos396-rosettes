module

public import NumberRosette.Energy
public import NumberRosette.Frozen

@[expose] public section

/-! # Decay on arbitrary finite arrays of spokes with summable weights -/
open Finset Filter SpokeEnergy
open scoped Topology
noncomputable section
namespace RosetteSieve

variable [σ : Selection]

def arrayEnergy (L N : ℕ) (D : Finset ℕ) (w : ℕ → ℝ) : ℝ :=
  energy D (range N) w (fun i j => centeredBit L N (i+1+j)) / (N:ℝ)^2

def average (L N : ℕ) (S : Finset ℕ) :=
  Chowla.mean N (fun n => ∏ i ∈ S, centeredBit L N (n+i))

lemma avg_le (L N : ℕ) (S : Finset ℕ) : |average L N S| ≤ 1 := by
  rw [average,Chowla.mean,abs_div,Nat.abs_cast]
  apply div_le_one_of_le₀ _ (by positivity)
  have h : Chowla.Law.UnitBound (centeredBit L) := center_bound L
  refine (abs_sum_le_sum_abs ..).trans ?_
  simpa using sum_le_card_nsmul (range N) _ 1 (fun i _ => h.prod_shifts S N (i+1))

lemma array_square (L N : ℕ) (D : Finset ℕ) (w : ℕ → ℝ) :
    arrayEnergy L N D w = ∑ S ∈ D.powerset.erase ∅,
      (∏ i ∈ S, w i) * (average L N S)^2 := by
  rw [arrayEnergy, squares, sum_div]
  refine sum_congr rfl fun S _ => ?_
  rw [average,Chowla.mean,div_pow,mul_div_assoc]

theorem arrays {L : ℕ} (h : ShiftDecay L) (D : ℕ → Finset ℕ)
    {w : ℕ → ℝ} (hw : ∀ i, 0 ≤ w i) (hs : Summable w) :
    Tendsto (fun N => arrayEnergy L N (D N) w) atTop (𝓝 0) := by
  let m := fun S : Finset ℕ => ∏ i ∈ S, w i
  let f := fun N (S : Finset ℕ) =>
    if S ∈ (D N).powerset.erase ∅ then m S * (average L N S)^2 else 0
  have he (N : ℕ) : arrayEnergy L N (D N) w = ∑' S, f N S := by
    rw [array_square,tsum_eq_sum (s:=(D N).powerset.erase ∅)
      (fun S hS => ite_eq_right hS)]
    exact sum_congr rfl fun _ hS => (ite_eq_left hS).symm
  have h₁ (S : Finset ℕ) : 0 ≤ m S := prod_nonneg (fun _ _ => hw _)
  have h₂ (N : ℕ) (S : Finset ℕ) :
      ‖f N S‖ ≤ m S * (average L N S)^2 := by
    unfold f
    have hp := mul_nonneg (h₁ S) (sq_nonneg (average L N S))
    split
    · exact (Real.norm_of_nonneg hp).le
    simpa using hp
  simp_rw [he]
  have hm : Summable m := summable_finsetProd_of_summable_nonneg hw hs
  have ht : ∀ S, Tendsto (fun N => f N S) atTop (𝓝 0) := by
    intro S
    rcases S.eq_empty_or_nonempty with rfl | hS
    · simp [f]
    have hv : Tendsto (fun N => average L N S) atTop (𝓝 0) := by
      simpa only [one_mul,average] using h 1 one_pos S hS
    exact squeeze_zero_norm (fun N => h₂ N S)
      (by simpa using (hv.pow 2).const_mul (m S))
  have hh : ∀ᶠ N in atTop, ∀ S, ‖f N S‖ ≤ m S := by
    refine Eventually.of_forall fun N S => (h₂ N S).trans ?_
    apply mul_le_of_le_one_right (h₁ S)
    simpa using (pow_le_one₀ (abs_nonneg _) (avg_le L N S) (n:=2))
  simpa only [tsum_zero] using
    tendsto_tsum_of_dominated_convergence (g:=fun _ => (0:ℝ)) hm ht hh

def energyAt (L N : ℕ) :=
  arrayEnergy L N (range (Nat.log 2 N)) (fun i => ((1:ℝ)/2)^(i+1))

theorem dyadic {L : ℕ} (h : ShiftDecay L) : Tendsto (energyAt L) atTop (𝓝 0) := by
  apply arrays h _ (fun i => by positivity)
  have hsum := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  simpa only [pow_succ] using hsum.mul_right (1/2)

end RosetteSieve
#print axioms RosetteSieve.arrays
#print axioms RosetteSieve.dyadic
