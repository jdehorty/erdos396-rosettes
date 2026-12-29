module

public import NumberRosette.Spokes

@[expose] public section
open Finset
noncomputable section
namespace RosetteSieve

def mean (P : Finset ℕ) (N : ℕ) := (∑ i ∈ range N, mask P (i+1)) / (N:ℝ)

variable {N M : ℕ} {P : Finset ℕ}

theorem mean_model (hP : ∀ p ∈ P, Nat.Prime p) (hn : 0 < N) (hm : N ≤ M) :
    |mean P N - model P M| ≤ (active P M).card / (N:ℝ) := by
  have h := progression (M:=M) (K:=N) (q:=1) hP
    (fun p hp => (hP _ hp).not_dvd_one) (a:=1) (by decide)
    (fun i hi => by omega)
  simp only [one_mul, Nat.add_comm 1] at h
  have hp : 0 < (N:ℝ) := by positivity
  rw [mean, div_sub' hp.ne',abs_div, abs_of_pos hp]
  exact div_le_div_of_nonneg_right h hp.le

theorem drift (hP : ∀ p ∈ P, Nat.Prime p) (hn : 0 < N) (hm : N ≤ M) (hu : M ≤ 2*N) :
    |mean P N - mean P M| ≤ 3 * (active P M).card / (M:ℝ) := by
  have h₁ := mean_model hP hn hm
  have h₂ := mean_model hP (hn.trans_le hm) le_rfl
  have hn' : 0 < (N:ℝ) := by positivity
  have hm' : 0 < (M:ℝ) := by exact_mod_cast hn.trans_le hm
  have hu' : (M:ℝ) ≤ 2*N := by exact_mod_cast hu
  have h : ((active P M).card:ℝ) / N ≤ 2 * (active P M).card / (M:ℝ) := by
    rw [div_le_div_iff₀ hn' hm']
    linarith only [mul_le_mul_of_nonneg_left hu' (Nat.cast_nonneg (α:=ℝ) (active P M).card)]
  rw [abs_sub_comm] at h₂
  rw [mul_div_assoc] at h ⊢
  exact (abs_sub_le _ (model P M) _).trans (by linarith only [h₁,h₂,h])

theorem centered (hP : ∀ p ∈ P, Nat.Prime p) (hn : 0 < N)
    {q a K : ℕ} (hc : ∀ p ∈ P, ¬ p ∣ q) (ha : 0 < a) (hk : K ≤ N)
    (hb : ∀ i < K, a+q*i ≤ N) :
    |(∑ i ∈ range K, (mask P (a+q*i)-mean P N))| ≤ 2 * (active P N).card := by
  have h := progression hP hc ha hb
  have hd := mean_model hP hn le_rfl
  rw [abs_sub_comm] at hd
  have h' := (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α:=ℝ) K)).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (by positivity))
  rw [mul_div_cancel₀ _ (by exact_mod_cast hn.ne' : (N:ℝ) ≠ 0)] at h'
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,card_range]
  apply (abs_sub_le _ ((K:ℝ)*model P N) _).trans
  rw [← mul_sub, abs_mul, Nat.abs_cast]
  linarith only [h,h']

/-- At each scale the selector can inspect any subset of the prime circles.
Only selected primes strictly above the cutoff can veto a position. -/
class Selection where
  test : ℕ → ℕ → Prop

/-- Testing all prime circles gives the usual smooth indicator. -/
@[instance_reducible] def allCircles : Selection := ⟨fun _ _ => True⟩

variable [σ : Selection]
open scoped Classical

def forbidden (X L M : ℕ) := (range (M+1)).filter fun p =>
  Nat.Prime p ∧ X < p^L ∧ σ.test X p
theorem smooth_mask (X L : ℕ) (hn : 0 < N) (hm : N ≤ M) :
    mask (forbidden X L M) N = if 0 < N ∧ ∀ p ∈ N.primeFactors, σ.test X p → p^L ≤ X
      then (1:ℝ) else 0 := by
  have eq : (∀ p ∈ forbidden X L M, ¬ p ∣ N) ↔
      0 < N ∧ ∀ p ∈ N.primeFactors, σ.test X p → p^L ≤ X := by
    constructor
    · intro h
      refine ⟨hn,fun p hp ht => ?_⟩
      obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp hp
      exact le_of_not_gt fun he => h p (mem_filter.mpr
        ⟨mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_of_dvd hn hd).trans hm)),hpr,he,ht⟩) hd
    · rintro ⟨_,h⟩ p hp hd
      obtain ⟨_,hpr,hx,ht⟩ := mem_filter.mp hp
      exact hx.not_ge (h p (Nat.mem_primeFactors.mpr ⟨hpr,hd,hn.ne'⟩) ht)
  simp only [mask,eq]
end RosetteSieve
#print axioms RosetteSieve.drift
#print axioms RosetteSieve.centered
#print axioms RosetteSieve.smooth_mask
