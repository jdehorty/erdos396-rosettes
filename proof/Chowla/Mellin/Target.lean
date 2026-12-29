/- Adapted from Vlado Vojdanovski, Ordinary Chowla, eb022d3b (Apache 2.0).
   Number Rosette project: positive dilation and cutoff-dependent letters. -/
module

public import Chowla.Mellin.Factors
public import Chowla.MarkedArithmetic.Bands
public import Chowla.PrimeTwist.PrimeCount

/-! # The uniform periodic and Archimedean estimate -/

@[expose] public noncomputable section
open Finset
namespace Chowla.Mellin
open MarkedArithmetic PrimeTwist

def saving (X : ℝ) := Real.log X ^ ((1:ℝ)/400)

/-- Exact data consumed from the letter at a terminal scale. -/
structure WindowInput [σr : Brush] (S T : Finset ℕ) (X Q : ℝ) (j : ℕ) : Prop where
  outer : Holds T
  small : ∀ g : ℕ, 1 ≤ g → (g:ℝ) ≤ saving X → ∀ n, σr.y (g*n) = σr.y n
  low : ∀ g : ℕ, 1 ≤ g → (g:ℝ) ≤ saving X →
    ∀ q : ℕ, [NeZero q] → (q:ℝ) ≤ saving X →
    ∀ χ : DirichletCharacter ℂ q, ∀ t : ℝ, |t| ≤ saving X ^ 2 →
    ‖cofactor S (X/g/Q) j χ t‖ ≤ 4*(X/g/Q) / saving X

/-- The interval family and each periodic weight may be selected after X.
The Archimedean parameter τ is common to every interval in the family. -/
def Target (ι : Type*) (X C : ℝ) : Prop :=
  ∀ [_σr : Brush] {S : Finset ℕ} {P D Q H K τ : ℝ} {j : ℕ},
    WindowInput S (dyadicPrimes Q) X Q j →
    BandBounds S P D H → BandBounds (dyadicPrimes Q) P Q H →
    D ≤ Q → Disjoint S (dyadicPrimes Q) →
    (Real.log X)^44 ≤ Q → Q ≤ X^((1:ℝ)/10) →
    (2*(⌈D⌉₊:ℝ))^j ≤ X^((1:ℝ)/10) →
    3*(H*(2+2*((j:ℝ)+1)))^(j+1) ≤ saving X →
    1 ≤ K → K < P → K ≤ saving X → |τ| ≤ X^C →
    ∀ {A : Finset ι} {B : ι → Finset ℕ}, Windows A B X → A.card * Q^5 * K ≤ X →
    ∀ (q : ι → ℕ) (ψ : ι → ℕ → ℂ),
      (∀ i ∈ A, 0 < q i ∧ (q i : ℝ) ≤ K) →
      (∀ i ∈ A, Function.Periodic (ψ i) (q i)) →
      (∀ i ∈ A, ∀ n, ‖ψ i n‖ ≤ 1) →
      ∑ i ∈ A, ‖∑ n ∈ B i, tagged S (dyadicPrimes Q) j n * ψ i n *
        (n:ℂ)^((τ:ℂ)*Complex.I)‖ ≤ X*(10^20 / saving X)*K^2

end Chowla.Mellin
