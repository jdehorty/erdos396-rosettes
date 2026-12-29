/- Adapted from Vlado Vojdanovski, Ordinary Chowla, eb022d3b (Apache 2.0).
   Number Rosette project: positive dilation and cutoff-dependent letters. -/
module
public import Mathlib
@[expose] public noncomputable section
open Complex
namespace Chowla.PrimeTwist
/-- The archimedean character at a positive integer. -/
def phase (u : ℝ) (n : ℕ) : ℂ := (n : ℂ) ^ ((u : ℂ) * I)

theorem norm_phase (u : ℝ) {n : ℕ} (hn : n ≠ 0) : ‖phase u n‖ = 1 := by
  have hp : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  rw [phase, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp]
  simp

theorem norm_phase_le (u : ℝ) (n : ℕ) : ‖phase u n‖ ≤ 1 := by
  by_cases hn : n = 0
  · subst n
    by_cases h : (u : ℂ) * I = 0
    · simp [phase, h]
    · simp [phase, Complex.zero_cpow h]
  · exact (norm_phase u hn).le

end Chowla.PrimeTwist
