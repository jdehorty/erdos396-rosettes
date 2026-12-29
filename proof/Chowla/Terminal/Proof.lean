/- Adapted from Vlado Vojdanovski, Ordinary Chowla, eb022d3b (Apache 2.0).
   Number Rosette project: positive dilation and cutoff-dependent letters. -/
module

public import Chowla.PrimeTwist.PrimeCount
public import Chowla.Terminal.Induction
public import Chowla.Minimax.Endpoint
public import Chowla.Forbidden.Aligned
public import Chowla.Lift.Lipschitz
public import Chowla.Vertical.Reduction
public import Chowla.Horizontal.Elimination
public import Chowla.MarkedGraph.Native
public import Chowla.Pair.Comparison
public import Chowla.StepDrop.Native
public import Chowla.PrimeTwist.SceneObstruction

/-! # The marked estimate for every native source -/

public section
set_option autoImplicit false

namespace Chowla.Terminal
open MarkedGraph

/-- The terminal dimension induction applies simultaneously to every geometry
in the finite family defining a native source. -/
theorem terminal_estimate (primeData : PrimeControl) : Minimax.TerminalBound := by
  have hb : (1000000 : ℝ) ≤ 1000000 := le_rfl
  have hd : AllDescent 1000000 := by
    refine all_descent primeData hb ?_
    intro a B C j _ _ _
    exact {
      detector := native_detector
      vertical := Vertical.reduction
      pair := fun s => by
        obtain ⟨c,hc,h⟩ := StepDrop.criterion.{0} s
        exact Pair.comparison hc h
      scalar := fun d => Lift.Poly.lipschitz.{0} primeData (d+1) 1
      alignment := Forbidden.aligned
      projection := fun s d _ => PrimeTwist.Spectrum.projection primeData hb s d
      elimination := fun s d _ => Horizontal.elimination a 1000000 B C j s d
    }
  exact fun _ _ _ _ _ hn => hd.marked hb hn

end Chowla.Terminal
