/- New Number Rosette interface for Vojdanovski’s ordinary Chowla framework. -/
module
public import Chowla.Ladder.Marked
public import Mathlib.Tactic.Linarith

/-! A frozen arithmetic row and its full range of admissible bases.
The integer N labels the experiment and never moves with the auxiliary scale. -/

@[expose] public section
open Filter
namespace Chowla.Ladder

def Close (c X : ℝ) (N : ℕ) : Prop := X ≤ c*N ∧ (N:ℝ) ≤ c*X

class Tape where
  atN : ℕ → Brush
  moves : ∀ p : ℕ, p.Prime → ∀ᶠ N in atTop, ∀ n, (atN N).y (p*n) = (atN N).y n
  small : ∀ c : ℝ, 1 ≤ c → ∀ᶠ X : ℝ in atTop, ∀ N, Close c X N →
    ∀ p : ℕ, p.Prime → Real.log p ≤ R X → ∀ n, (atN N).y (p*n) = (atN N).y n
  input : ∀ (c a b B C : ℝ) (J : ℕ), 1 ≤ c → ∀ᶠ X : ℝ in atTop, ∀ N, Close c X N →
    ∀ x : ℝ, X/8 ≤ x → Real.log x ≤ Real.log X + ((J:ℝ)+10)*R X →
    ∀ P Q h S, TerminalWindow x P Q h S a b B C →
      Admissible (atN N) x S Q J

end Chowla.Ladder
