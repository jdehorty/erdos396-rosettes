module

public import Chowla.Terminal.Proof
public import Chowla.Minimax.Complete
public import Chowla.Direct.Main

@[expose] public section

/-! # From a varying arithmetic row to all of its nonempty centered moments.
Adapted from V. Vojdanovski, Chowla.lean, revision eb022d3b, Apache 2.0.
The analytic dependence on primes is localized in PrimeControl. -/
namespace Chowla
theorem transfer [Ladder.Tape] (ht : Wave.Tracked) (pr : PrimeControl) : Wave.Moments :=
  Minimax.ordinary_of_native ht pr.theta (Terminal.terminal_estimate pr)
    Minimax.all_comparisons Direct.exists_source Direct.exists_native_inverse
end Chowla
#print axioms Chowla.transfer
