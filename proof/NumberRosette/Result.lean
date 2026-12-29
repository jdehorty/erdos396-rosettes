import NumberRosette.Conditional
import NumberRosette.Uniform
import PrimeCircle.Discharged


/-! # Number Rosette correlations and the smooth affine law -/
open Filter
open scoped Topology
namespace RosetteSieve

theorem selected_affine (E : ℕ → ℕ → Prop) : SelectedLaw E :=
  selected_of_primes PrimeCircle.prime_estimates E

theorem arbitrary_circles {ι : Type} (L : ℕ) (hl : 2 ≤ L)
    (s : Finset ι) (a b : ι → ℕ) (ha : ∀ i ∈ s, 0 < a i)
    (hab : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → a i * b j ≠ a j * b i)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ (E : ℕ → Prop) (lo hi : ℕ), hi ≤ 2*X →
      |discrepancy L s a b X E lo hi| < ε :=
  uniformity selected_affine L hl s a b ha hab ε hε

local instance : Selection := allCircles

theorem smooth_shifts (L : ℕ) (hl : 2 ≤ L) : ShiftDecay L :=
  correlations PrimeCircle.prime_estimates L hl

theorem energy_decay (L : ℕ) (hl : 2 ≤ L) :
    Tendsto (energyAt L) atTop (𝓝 0) := dyadic (smooth_shifts L hl)

theorem smooth_affine : H1 := full_law (selected_affine allCircles.test)

end RosetteSieve
#print axioms RosetteSieve.smooth_shifts
#print axioms RosetteSieve.energy_decay
#print axioms RosetteSieve.smooth_affine
#print axioms RosetteSieve.arbitrary_circles
