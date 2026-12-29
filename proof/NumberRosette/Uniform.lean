module

public import NumberRosette.Law

@[expose] public section

/-! # Uniformity over adaptive choices of the forbidden circles

A selector picks primes to inspect at the current scale. Fix the affine forms
and depth, but allow every selector and both interval endpoints to be chosen
after looking at that entire scale. The center follows the selector.
-/
open Filter Finset
open scoped Classical Topology
noncomputable section
namespace RosetteSieve
variable {ι : Type}

def inspect (L X : ℕ) (E : ℕ → Prop) (m : ℕ) : ℝ :=
  if 0 < m ∧ ∀ p ∈ m.primeFactors, E p → p^L ≤ X then 1 else 0

def discrepancy (L : ℕ) (s : Finset ι) (a b : ι → ℕ)
    (X : ℕ) (E : ℕ → Prop) (lo hi : ℕ) : ℝ :=
  ((∑ n ∈ Icc lo hi, ∏ i ∈ s, inspect L X E (a i*n+b i)) -
    ((Icc lo hi).card:ℝ)*((∑ m ∈ Icc 1 X, inspect L X E m)/(X:ℝ)) ^ s.card) / (X:ℝ)

theorem uniformity (h : ∀ E, SelectedLaw E) (L : ℕ) (hl : 2 ≤ L)
    (s : Finset ι) (a b : ι → ℕ) (ha : ∀ i ∈ s, 0 < a i)
    (hab : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → a i * b j ≠ a j * b i)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ (E : ℕ → Prop) (lo hi : ℕ), hi ≤ 2*X →
      |discrepancy L s a b X E lo hi| < ε := by
  let bad (X : ℕ) := ∃ (E : ℕ → Prop) (lo hi : ℕ),
    hi ≤ 2*X ∧ ε ≤ |discrepancy L s a b X E lo hi|
  have pick (X : ℕ) : ∃ (E : ℕ → Prop) (lo hi : ℕ),
      hi ≤ 2*X ∧ (bad X → ε ≤ |discrepancy L s a b X E lo hi|) := by
    by_cases hx : bad X
    · obtain ⟨E,l,r,hr,he⟩ := hx
      exact ⟨E,l,r,hr,fun _ => he⟩
    exact ⟨fun _ => False,0,0,Nat.zero_le _,fun hb => (hx hb).elim⟩
  choose E l r hr he using pick
  have ht : Tendsto (fun X => discrepancy L s a b X (E X) (l X) (r X)) atTop (𝓝 0) :=
    h E L hl ι s a b ha hab l r (Eventually.of_forall hr)
  filter_upwards [Metric.tendsto_nhds.mp ht ε hε] with X hx e m n hn
  rw [Real.dist_eq,sub_zero] at hx
  exact lt_of_not_ge fun herr => hx.not_ge (he X ⟨e,m,n,hn,herr⟩)

end RosetteSieve
#print axioms RosetteSieve.uniformity
