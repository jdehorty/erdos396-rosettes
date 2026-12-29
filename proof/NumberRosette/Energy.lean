module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring

@[expose] public section

/-! A finite test for the Number Rosette smoothness law.
Two independent starts read the same set of offsets. -/
namespace SpokeEnergy
open Finset
noncomputable section

variable {ι α : Type} [DecidableEq ι] (D : Finset ι) (A : Finset α) (w : ι → ℝ) (u : α → ι → ℝ)

def energy : ℝ :=
  (∑ n ∈ A, ∑ m ∈ A, ∏ i ∈ D, (1 + w i * u n i * u m i)) - (A.card:ℝ)^2

theorem squares : energy D A w u =
    ∑ S ∈ D.powerset.erase ∅, (∏ i ∈ S, w i) * (∑ n ∈ A, ∏ i ∈ S, u n i)^2 := by
  classical
  let g := fun (S : Finset ι) => (∏ i ∈ S, w i) * (∑ n ∈ A, ∏ i ∈ S, u n i)^2
  have h : (∑ n ∈ A, ∑ m ∈ A, ∏ i ∈ D, (1 + w i * u n i * u m i)) =
      ∑ S ∈ D.powerset, g S := by
    simp only [prod_one_add,prod_mul_distrib]
    rw [show (∑ n ∈ A, ∑ m ∈ A, ∑ S ∈ D.powerset, (∏ i ∈ S, w i) *
        (∏ i ∈ S, u n i) * (∏ i ∈ S, u m i)) =
        ∑ S ∈ D.powerset, ∑ n ∈ A, ∑ m ∈ A, (∏ i ∈ S, w i) *
        (∏ i ∈ S, u n i) * (∏ i ∈ S, u m i) from by
          simp_rw [sum_comm (s:=A) (t:=D.powerset)]]
    apply sum_congr rfl
    intro S _
    simp only [g, ← mul_sum, ← sum_mul, sq, mul_assoc]
  rw [energy,h,← add_sum_erase _ _ (show ∅ ∈ D.powerset by simp)]
  have hz : g ∅ = (A.card:ℝ)^2 := by simp [g]
  rw [hz,add_comm,add_sub_cancel_right]
theorem detect (hw : ∀ i, 0 ≤ w i) (S : Finset ι) (hs : S ⊆ D) (hne : S.Nonempty) :
    (∏ i ∈ S, w i) * (∑ n ∈ A, ∏ i ∈ S, u n i)^2 ≤ energy D A w u := by
  classical
  rw [squares]
  exact single_le_sum (f:=fun T => (∏ i ∈ T, w i) * (∑ n ∈ A, ∏ i ∈ T, u n i)^2)
    (fun T _ => mul_nonneg (prod_nonneg fun i _ => hw i) (sq_nonneg _))
    (mem_erase.mpr ⟨hne.ne_empty,mem_powerset.mpr hs⟩)
end
end SpokeEnergy
#print axioms SpokeEnergy.squares
#print axioms SpokeEnergy.detect
