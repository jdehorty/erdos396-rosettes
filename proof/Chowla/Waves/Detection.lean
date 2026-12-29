/- Adapted from Vlado Vojdanovski, Ordinary Chowla, eb022d3b (Apache 2.0).
   Number Rosette project: positive dilation and cutoff-dependent letters. -/
module

public import Chowla.Waves.Tracking
public import Chowla.Sieve.Endpoint
public import Chowla.Sieve.Selection
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The two independent inputs to ordinary Chowla -/

@[expose] public section
open Filter Finset
open scoped Topology
noncomputable section
open scoped Classical ComplexConjugate BigOperators
namespace Chowla.Wave
open Levels Levels.Harmonic Raise


open Law Sieve Ladder
variable [t : Tape]

theorem MarkedDecay.tests [w : Palette] {A : Source} (h : MarkedDecay A) (u : Cut)
    (hc : Tracks u w) : Sieve.MarkedTests u (fun U => U ∈ A.tests) := by
  intro η hη
  filter_upwards [h.maximal u η hη] with P hp d U hu
  apply le_trans _ (hp d U hu)
  exact hc.score P _ (fun i j => by simpa [Sieve.sampleWave] using A.bound (hu i) j.val)

/-- The interval inverse theorem with the harmonic estimate for each fixed witness class. -/
def Detectors : Prop :=
  ∀ j : ℕ, 2 ≤ j → ∀ δ : ℝ, 0 < δ →
    ∃ (κ : ℝ) (A : Source), 0 < κ ∧
      (∀ᶠ P : ℕ in atTop, InverseOn j P δ κ (fun U => U ∈ A.tests)) ∧ MarkedDecay A

theorem Detectors.waveDetection [w : Palette] (hd : Detectors) (u : Cut) (hc : Tracks u w) (j : ℕ) (hj : 2 ≤ j) :
    Sieve.WaveDetection u j := by
  refine Sieve.waveDetection_of_inverse fun δ hδ => ?_
  obtain ⟨κ,A,hκ,hinv,hm⟩ := hd j hj δ hδ
  exact ⟨κ, (fun U => U ∈ A.tests), hκ, ⟨_,A.zero⟩, fun _ h => A.bound h,hinv,hm.tests u hc⟩

theorem shifted (ht : Tracked) (hr : ∀ [_w : Palette] (u : Cut), Recovery u)
    (hd : Detectors) : Moments :=
  moments_of_tests ht elementary_prime_count hr fun u hc s hs =>
    detection_of_waves hs (le_max_left s.card 2) (hd.waveDetection u hc _ (le_max_right _ _))

end Chowla.Wave

