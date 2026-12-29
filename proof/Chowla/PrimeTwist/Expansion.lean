/- Adapted from Vlado Vojdanovski, Ordinary Chowla, eb022d3b (Apache 2.0).
   Number Rosette project: positive dilation and cutoff-dependent letters. -/
module

public import Chowla.PrimeTwist.PrimeCount

/-!
# Prime sums for the expansion argument

Uniformity holds for all polynomially bounded moduli and frequencies.
Only the prime-sum input to expansion is treated here. Its lower cutoff
on the prime scale is a 44th power of the logarithm.
-/

@[expose] public noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace Chowla.PrimeTwist

theorem eventually_norm_twisted_prime_expansion (primeData : Chowla.PrimeControl)
    (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ Y : ℝ in atTop, ∀ Q : ℝ, Real.log Y ^ 44 ≤ Q → Q ≤ Y →
      ∀ (N : ℕ) [NeZero N], (N : ℝ) ≤ Y ^ C →
      ∀ (χ : DirichletCharacter ℂ N) (u : ℝ), |u| ≤ Y ^ C →
      ‖∑ p ∈ dyadicPrimes Q, χ p * (p : ℂ) ^ ((u : ℂ) * I)‖ ≤
        (if χ = 1 then 96 * ((dyadicPrimes Q).card : ℝ) / (1 + |u|) else 0) +
        576000 * ((dyadicPrimes Q).card : ℝ) ^ ((2 : ℝ) / 3) := primeData.twist C hC
end Chowla.PrimeTwist
