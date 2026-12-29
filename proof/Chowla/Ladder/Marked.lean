/- Adapted from Vlado Vojdanovski, Ordinary Chowla, eb022d3b (Apache 2.0).
   Number Rosette project: positive dilation and cutoff-dependent letters. -/
module

public import Chowla.Ladder.Chain
public import Chowla.Law.Band
public import Chowla.Mellin.Target

/-! # Terminal input at fixed powers of the logarithm

Only one dyadic interval of starts, a fixed number J of ordered
prime factors and a saving of one factor of log log x are required.
-/

@[expose] public section
noncomputable section
open Filter

namespace Chowla.Ladder
open Levels Levels.Harmonic Levels.Band

structure TerminalWindow (x : ℝ) (P Q h : ℕ) (S : Finset ℕ)
    (a B₀ B C₁ : ℝ) : Prop where
  large : 1 < x
  scale : 1 ≤ R x
  posP : 2 ≤ P
  posQ : 2 ≤ Q
  lowerP : a * R x ≤ Real.log P
  upperP : Real.log P ≤ R x
  lowerQ : B₀ * R x ≤ Real.log Q
  upperQ : Real.log Q ≤ B * R x
  length : Q^20 ≤ h
  upper : Real.log h ≤ C₁ * R x
  primes : S ⊆ Law.primes P
  massP : 1/(R x)^5 ≤ mass S
  massQ : 1/(R x)^5 ≤ mass (Law.primes Q)

/-- A single local estimate on the starts in [x,2x). -/
def OnDyadic (W : Waves) (f : Word) (x : ℝ) (h : ℕ) : Prop :=
  ∃ M : ℕ → ℝ, (∀ u ∈ points x (2*x), 0 ≤ M u) ∧
    (∀ u ∈ points x (2*x), Sliding.Envelope W f u h (M u)) ∧
    ∑ u ∈ points x (2*x), M u ≤ x * h * (1/R x)

/-- A frozen row need only respect the two selected bands and small divisors. -/
def Admissible (r : Brush) (x : ℝ) (S : Finset ℕ) (Q j : ℕ) : Prop :=
  @Mellin.WindowInput r S (Law.primes Q) ⌈x⌉₊ Q j

/-- The upper exponent for the length may depend on J. -/
def Marked (W : Waves) : Prop :=
  ∃ B₀ : ℝ, 2 ≤ B₀ ∧ ∀ a B : ℝ, 0 < a → B₀ ≤ B →
    ∀ᶠ J : ℕ in atTop, ∀ C₁ : ℝ, 0 < C₁ →
      ∀ᶠ x : ℝ in atTop, ∀ (P Q h : ℕ) (S : Finset ℕ),
        TerminalWindow x P Q h S a B₀ B C₁ →
        ∀ r : Brush, Admissible r x S Q J →
        OnDyadic W (fun n => (@F r S (mark (Law.primes Q)) J n : ℂ)) x h

end Chowla.Ladder
