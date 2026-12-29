module

public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section
/-! A finite Rosette sieve at a fixed smoothness cutoff. -/
open Finset
noncomputable section
namespace RosetteSieve

def wheel (s : Finset ℕ) := ∏ p ∈ s, p
def mask (P : Finset ℕ) (n : ℕ) : ℝ := if ∀ p ∈ P, ¬ p ∣ n then 1 else 0
def active (P : Finset ℕ) (M : ℕ) := P.powerset.filter fun s => wheel s ≤ M
def model (P : Finset ℕ) (M : ℕ) : ℝ :=
  ∑ s ∈ active P M, (-1:ℝ)^s.card / wheel s

variable {P : Finset ℕ} {M n : ℕ}

theorem wheel_pos (hP : ∀ p ∈ P, Nat.Prime p) : 0 < wheel P :=
  prod_pos fun p hp => (hP p hp).pos

theorem recover (hP : ∀ p ∈ P, Nat.Prime p) :
    Set.InjOn wheel (P.powerset : Set (Finset ℕ)) := by
  intro s hs t ht he
  rw [← Nat.primeFactors_prod (s:=s) (fun p hp => hP p (mem_powerset.mp hs hp)),
      ← Nat.primeFactors_prod (s:=t) (fun p hp => hP p (mem_powerset.mp ht hp))]
  exact congrArg Nat.primeFactors he

theorem unfold_mask (hP : ∀ p ∈ P, Nat.Prime p) (hn : 0 < n) (hm : n ≤ M) :
    mask P n = ∑ s ∈ active P M, if wheel s ∣ n then (-1:ℝ)^s.card else 0 := by
  have h : mask P n = ∏ p ∈ P, (1 + if p ∣ n then (-1:ℝ) else 0) := by
    rw [mask, ← prod_boole]
    apply prod_congr rfl
    intro p _
    by_cases hp : p ∣ n <;> simp [hp]
  rw [h,prod_one_add,active,sum_filter]
  refine sum_congr rfl fun s hs => ?_
  have hp : ∀ p ∈ s, Nat.Prime p := fun p h => hP p (mem_powerset.mp hs h)
  have he : (∀ p ∈ s, p ∣ n) ↔ wheel s ∣ n := by
    constructor
    · intro ha
      have hb : s ⊆ n.primeFactors := fun p h =>
        Nat.mem_primeFactors.mpr ⟨hp p h,ha p h,hn.ne'⟩
      exact (prod_dvd_prod_of_subset _ _ id hb).trans (Nat.prod_primeFactors_dvd n)
    · exact fun hd p h => (dvd_prod_of_mem id h).trans hd
  have eq : (∏ p ∈ s, if p ∣ n then (-1:ℝ) else 0) =
      (∏ _p ∈ s, (-1:ℝ)) * ∏ p ∈ s, if p ∣ n then (1:ℝ) else 0 := by
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro p _
    split <;> simp
  simp only [eq, prod_const, prod_boole, he]
  by_cases hd : wheel s ∣ n
  · simp [hd,(Nat.le_of_dvd hn hd).trans hm]
  · simp [hd]

theorem compare_counts (hP : ∀ p ∈ P, Nat.Prime p)
    (u : ℕ → ℕ) (K : ℕ) (hu : ∀ i ∈ range K, 0 < u i ∧ u i ≤ M)
    (ht : ∀ s ∈ active P M,
      |(∑ i ∈ range K, if wheel s ∣ u i then (1:ℝ) else 0) - (K:ℝ)/wheel s| ≤ 1) :
    |(∑ i ∈ range K, mask P (u i)) - K * model P M| ≤ (active P M).card := by
  have h (i : ℕ) (hi : i ∈ range K) := unfold_mask hP (hu i hi).1 (hu i hi).2
  rw [sum_congr rfl h, sum_comm, model, mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  suffices hh : ∀ s ∈ active P M, |(∑ i ∈ range K,
      if wheel s ∣ u i then (-1:ℝ)^s.card else 0) - K*((-1:ℝ)^s.card / wheel s)| ≤ 1 by
    simpa using sum_le_sum hh
  intro s hs
  have he := ht s hs
  rw [show (∑ i ∈ range K, if wheel s ∣ u i then (-1:ℝ)^s.card else 0) =
      (-1:ℝ)^s.card * ∑ i ∈ range K, if wheel s ∣ u i then (1:ℝ) else 0 by
        rw [mul_sum]; simp [mul_ite],
    show (K:ℝ)*((-1:ℝ)^s.card / wheel s) = (-1:ℝ)^s.card*(K/wheel s) by ring,
    ← mul_sub,abs_mul,abs_pow]
  simpa using he

end RosetteSieve
