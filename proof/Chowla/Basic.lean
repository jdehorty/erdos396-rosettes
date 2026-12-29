/- Adapted from Vlado Vojdanovski, Ordinary Chowla, eb022d3b (Apache 2.0).
   Number Rosette project: positive dilation and cutoff-dependent letters. -/
module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Analysis.SpecificLimits.Normed

/-! # Ordinary correlations of a finite alphabet -/

@[expose] public section
open Filter
open scoped Topology
namespace Chowla

/-- Positive orientation for the multiplier, separate from the letters. -/
noncomputable def L (_d : ℕ) : ℝ := 1

/-- At fixed scale X there is one real letter at each integer. Every fixed
multiplier eventually preserves all of these letters simultaneously. -/
class Palette where
  ink : ℕ → ℕ → Fin 3
  key : Fin 3 → ℝ
  bounded : ∀ i, |key i| ≤ 1
  fixed : ∀ d : ℕ, 0 < d → ∀ᶠ X : ℕ in atTop, ∀ n, ink X (d*n) = ink X n

noncomputable def tile [ϖ : Palette] (X n : ℕ) : ℝ := ϖ.key (ϖ.ink X n)

theorem tile_unit [ϖ : Palette] (X n : ℕ) : |tile X n| ≤ 1 := ϖ.bounded _

theorem tile_fixed [ϖ : Palette] {d : ℕ} (hd : 0 < d) :
    ∀ᶠ X : ℕ in atTop, ∀ n, tile X (d*n) = tile X n :=
  (ϖ.fixed d hd).mono fun _ h n => congrArg ϖ.key (h n)

/-- The ordinary mean over the integers from one to N. -/
noncomputable def mean (N : ℕ) (f : ℕ → ℝ) : ℝ :=
  (∑ i ∈ Finset.range N, f (i+1)) / (N : ℝ)

/-- All nonempty finite shifted products have vanishing ordinary mean. -/
def ShiftChowla [Palette] : Prop :=
  ∀ s : Finset ℕ, s.Nonempty →
    Tendsto (fun N => mean N (fun n => ∏ h ∈ s, tile N (n+h))) atTop (𝓝 0)

end Chowla
