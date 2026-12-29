module

public import NumberRosette.Transfer
public import NumberRosette.Law
public import NumberRosette.AllEnergy

@[expose] public section

/-! # Number Rosette transfer from two estimates about primes -/
open Filter Chowla
open scoped Topology
namespace RosetteSieve

variable [σ : RosetteSieve.Selection]

theorem correlations (pr : PrimeControl) (L : ℕ) (hl : 2 ≤ L) : ShiftDecay L := by
  apply shift hl
  intro d hd
  let _ : Ladder.Tape := frozen hl hd
  exact Chowla.transfer (tracks hl hd) pr

omit σ in
theorem selected_of_primes (pr : PrimeControl) (E : ℕ → ℕ → Prop) : SelectedLaw E := by
  let _ : Selection := ⟨E⟩
  exact affine_law (correlations pr)

omit σ in
theorem h1_of_primes (pr : PrimeControl) : H1 :=
  full_law (selected_of_primes pr allCircles.test)

theorem energy_of_primes (pr : PrimeControl) (L : ℕ) (hl : 2 ≤ L) :
    Tendsto (energyAt L) atTop (𝓝 0) := dyadic (correlations pr L hl)

end RosetteSieve
#print axioms RosetteSieve.correlations
#print axioms RosetteSieve.h1_of_primes
#print axioms RosetteSieve.energy_of_primes
