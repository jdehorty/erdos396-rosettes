/- Adapted from Vlado Vojdanovski, Ordinary Chowla, eb022d3b (Apache 2.0).
   Number Rosette project: positive dilation and cutoff-dependent letters. -/
module

public import Mathlib
public import Chowla.Ladder.Theta

/-!
# Counting primes in a real dyadic range

The estimate for theta gives the needed dyadic cardinality comparison even with
the half-open endpoint convention. An interior interval keeps endpoint
rounding out of the lower bound.
-/

@[expose] public noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace Chowla.PrimeTwist

open Finset

/-- Primes in the half-open dyadic range. -/
def dyadicPrimes (Q : ℝ) : Finset ℕ := (Ico ⌈Q⌉₊ ⌈2 * Q⌉₊).filter Nat.Prime

theorem mem_dyadicPrimes {Q : ℝ} {p : ℕ} :
    p ∈ dyadicPrimes Q ↔ Q ≤ p ∧ (p : ℝ) < 2 * Q ∧ p.Prime := by
  simp only [dyadicPrimes, mem_filter, mem_Ico, Nat.ceil_le, Nat.lt_ceil, and_assoc]

end Chowla.PrimeTwist

namespace Chowla
open PrimeTwist

/-- Arithmetic inputs. No dependency on the analytic proof of either estimate. -/
structure PrimeControl : Prop where
  theta : Ladder.Theta
  twist : ∀ (C : ℝ), 0 ≤ C →
    ∀ᶠ Y : ℝ in atTop, ∀ Q : ℝ, Real.log Y ^ 44 ≤ Q → Q ≤ Y →
      ∀ (N : ℕ) [NeZero N], (N : ℝ) ≤ Y ^ C →
      ∀ (χ : DirichletCharacter ℂ N) (u : ℝ), |u| ≤ Y ^ C →
      ‖∑ p ∈ dyadicPrimes Q, χ p * (p : ℂ) ^ ((u : ℂ) * I)‖ ≤
        (if χ = 1 then 96 * ((dyadicPrimes Q).card : ℝ) / (1 + |u|) else 0) +
        576000 * ((dyadicPrimes Q).card : ℝ) ^ ((2 : ℝ) / 3)

end Chowla
namespace Chowla.PrimeTwist
open Finset

theorem theta_close (pr : Ladder.Theta) :
    ∀ᶠ x : ℝ in atTop, |Chebyshev.theta x - x| ≤ x / 16 := by
  filter_upwards [pr, Real.tendsto_log_atTop.eventually (eventually_ge_atTop 4),
    eventually_ge_atTop 0] with x h hl hx
  exact h.trans (div_le_div_of_nonneg_left hx (by norm_num) (by nlinarith))

/-- The lower bound needed to express the principal contribution using the actual
number of primes in the interval. -/
theorem dyadic_lower_of_theta (primeData : Ladder.Theta) :
    ∀ᶠ Q : ℝ in atTop, Q / Real.log Q ≤ 8 * (dyadicPrimes Q).card := by
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.1 (theta_close primeData)
  filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop x₀] with Q hQ h₀
  have hQ0 : 0 < Q := by linarith
  have hlog : 0 < Real.log Q := Real.log_pos (by linarith)
  let x := 3 * Q / 2
  have hQx : Q ≤ x := by unfold x; linarith
  have hx2 : x < 2 * Q := by unfold x; linarith
  have hθ : Q / 4 ≤ Chebyshev.theta x - Chebyshev.theta Q := by
    have h₁ := (abs_le.mp (hx₀ Q h₀)).2
    have h₂ := (abs_le.mp (hx₀ x (h₀.trans hQx))).1
    unfold x at *
    linarith
  let S := (Ioc 0 ⌊Q⌋₊).filter Nat.Prime
  let T := (Ioc 0 ⌊x⌋₊).filter Nat.Prime
  have hST : S ⊆ T := by
    intro p hp
    obtain ⟨hp, hp'⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(mem_Ioc.mp hp).1,
      (mem_Ioc.mp hp).2.trans (Nat.floor_mono hQx)⟩, hp'⟩
  have hsub : T \ S ⊆ dyadicPrimes Q := by
    intro p hp
    obtain ⟨hpt, hps⟩ := mem_sdiff.mp hp
    obtain ⟨hpt, hp'⟩ := mem_filter.mp hpt
    obtain ⟨hp₀, hpx⟩ := mem_Ioc.mp hpt
    have hqp : ⌊Q⌋₊ < p := lt_of_not_ge (fun h => hps (mem_filter.mpr
      ⟨mem_Ioc.mpr ⟨hp₀, h⟩, hp'⟩))
    exact mem_dyadicPrimes.mpr ⟨(Nat.floor_lt hQ0.le |>.mp hqp).le,
      lt_of_le_of_lt ((Nat.le_floor_iff (hQ0.le.trans hQx)).mp hpx) hx2, hp'⟩
  have hu : Chebyshev.theta x - Chebyshev.theta Q ≤
      (dyadicPrimes Q).card * (2 * Real.log Q) := by
    change (∑ p ∈ T, Real.log p) - (∑ p ∈ S, Real.log p) ≤ _
    rw [← sum_sdiff_eq_sub hST, ← nsmul_eq_mul, ← sum_const]
    refine (sum_le_sum_of_subset_of_nonneg hsub (fun p hp _ =>
      Real.log_nonneg (by exact_mod_cast (mem_dyadicPrimes.mp hp).2.2.one_lt.le))).trans ?_
    refine sum_le_sum (fun p hp => ?_)
    obtain ⟨hpQ, hp₂, _⟩ := mem_dyadicPrimes.mp hp
    have hp0 : 0 < (p : ℝ) := hQ0.trans_le hpQ
    have := Real.log_le_log hp0 (show (p : ℝ) ≤ Q ^ 2 by nlinarith)
    rw [Real.log_pow] at this
    norm_num at this
    exact this
  rw [div_le_iff₀ hlog]
  linarith

theorem eventually_theta_close (pr : PrimeControl) :
    ∀ᶠ x : ℝ in atTop, |Chebyshev.theta x - x| ≤ x / 16 := theta_close pr.theta

theorem eventually_dyadic_lower (pr : PrimeControl) :
    ∀ᶠ Q : ℝ in atTop, Q / Real.log Q ≤ 8 * (dyadicPrimes Q).card :=
  dyadic_lower_of_theta pr.theta

end Chowla.PrimeTwist
