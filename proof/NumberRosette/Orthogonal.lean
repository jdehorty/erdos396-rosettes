module

public import NumberRosette.Frozen
public import Chowla.Law.Actions
public import Chowla.Law.Quadratic

@[expose] public section

/-! # Orthogonal translates along a sparse grid
Moving the upper endpoint by a fixed number of steps costs zero in the limit.
Cauchy on the full grid then deals with an arbitrary fixed stride. -/
open Finset Filter Chowla.Law
open scoped Topology
noncomputable section
namespace RosetteSieve

variable {L A M d : ℕ} {F : ℕ → Obs} {f : Obs}

def before (w : ℕ → ℕ) : Obs := fun X n => if n ≤ w X then 1 else 0

theorem before_unit (w : ℕ → ℕ) : UnitBound (before w) := by
  intro X n
  unfold before
  split <;> simp

theorem stationary (u : Cut) (d : ℕ) (w : ℕ → ℕ) (hf : UnitBound f) (a : ℕ) :
    I u d (fun X n => before w X n * f X (n+a)) =
      I u d (fun X n => before w X n * f X n) := by
  have hw := (before_unit w).bdd
  have hs := I_shift u d (hw.mul hf.bdd) a
  let g : Obs := fun X n => before w X n * f X (n+a)
  let j : Obs := fun X n => before w X (n+a) * f X (n+a)
  have hg : Bdd g := hw.mul (hf.bdd.comp (·+a))
  have hj : Bdd j := (hw.mul hf.bdd).comp (·+a)
  have h₁ := hw.sub (hw.comp (·+a))
  have h₂ : I u d (fun X n => before w X n - before w X (n+a)) = 0 := by
    rw [I_sub u d hw (hw.comp (·+a)),I_shift u d hw,sub_self]
  have h₃ : |I u d (fun X n => g X n - j X n)| ≤ 0 := by
    rw [← h₂]
    apply (abs_I_le u d (hg.sub hj)).trans
    apply I_mono u d (hg.sub hj).abs h₁
    intro X n
    unfold g j before
    split_ifs <;> simp
    all_goals first | exact hf X (n+a) | omega
  rw [I_sub u d hg hj] at h₃
  exact (sub_eq_zero.mp (abs_nonpos_iff.mp h₃)).trans hs

theorem bessel (u : Cut) (d : ℕ) (hf : ∀ i, UnitBound (F i))
    (ho : ∀ i j : ℕ, i ≠ j → I u d (fun X n => F i X n * F j X n) = 0)
    (K : ℕ) :
    I u d (fun X n => (∑ i ∈ range K, F i X n)^2) ≤ (K:ℝ)*d := by
  let T := range K
  let G := fun i j X n => F i X n * F j X n
  have hg (i j : ℕ) : Bdd (G i j) := (hf i).bdd.mul (hf j).bdd
  have hg' (i : ℕ) : Bdd (fun X n => ∑ j ∈ T, G i j X n) :=
    bdd_sum T (G i) (fun j _ => hg i j)
  have he : (fun X n => (∑ i ∈ range K, F i X n)^2) =
      (fun X n => ∑ i ∈ T, ∑ j ∈ T, G i j X n) := by
    funext X n
    simp only [T,G,sq,sum_mul,mul_sum]
    rw [sum_comm]
  rw [he,I_sum u d T _ (fun i _ => hg' i)]
  apply le_trans _ (show T.card • (d:ℝ) ≤ (K:ℝ)*d by simp [T])
  apply sum_le_card_nsmul
  intro i hi
  rw [I_sum u d T (G i) (fun j _ => hg i j),sum_eq_single_of_mem i hi]
  · apply (le_abs_self _).trans
    apply le_trans (I_abs_bound u d (C:=1) ?_) (by simp)
    intro X n
    rw [show G i i X n = F i X n * F i X n from rfl,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hf i X n)).trans (hf i X n)
  intro j _ hji
  exact ho i j hji.symm

theorem sparse_sq (u : Cut) (w : ℕ → ℕ) (ha : 0 < A) (hf : Bdd f) :
    I u 2 (fun X n => (before w X n * f X (A*n))^2) ≤
      I u (A*2) (fun X n => (f X n)^2) := by
  have h := hf.comp (A*·)
  refine le_trans (b:=I u 2 (fun X n => (f X (A*n))^2)) ?_ ?_
  · apply I_mono u 2 ((before_unit w).bdd.mul h).sq h.sq
    intro X n
    unfold before
    split
    · simp
    simpa using sq_nonneg (f X (A*n))
  rw [← I_dilate u 2 (fun X n => (f X n)^2) ha]
  have he : Bdd (fun X n => if A ∣ n then (f X n)^2 else 0) := by
    obtain ⟨c,hc⟩ := hf.sq
    refine ⟨c,?_⟩
    intro X n
    change |if A ∣ n then (f X n)^2 else 0| ≤ c
    split
    · exact hc X n
    rw [abs_zero]; exact (abs_nonneg _).trans (hc X n)
  apply I_mono u _ he hf.sq
  intro X n
  split
  · exact le_rfl
  exact sq_nonneg _

theorem orthogonal (u : Cut) (w : ℕ → ℕ) (ha : 0 < A)
    (hf : ∀ i, UnitBound (F i))
    (ho : ∀ i j : ℕ, i ≠ j → I u (A*2) (fun X n => F i X n * F j X n) = 0)
    {x : ℝ} (he : ∀ i, I u 2 (fun X n => before w X n * F i X (A*n)) = x) :
    x = 0 := by
  by_contra hne
  have hp := sq_pos_of_ne_zero hne
  obtain ⟨K,hK⟩ := exists_nat_gt ((2:ℝ)*(A*2:ℕ)/x^2)
  have hk : 0 < (K:ℝ) := lt_trans (by positivity) hK
  let t : Obs := fun X n => ∑ i ∈ range K, F i X n
  have hb : Bdd t := bdd_sum _ F (fun i _ => (hf i).bdd)
  have hz := (I_sq_le u 2 ((before_unit w).bdd.mul (hb.comp (A*·)))).trans
    (mul_le_mul_of_nonneg_left ((sparse_sq u w ha hb).trans (bessel u (A*2) hf ho K))
      (Nat.cast_nonneg _))
  have hx : I u 2 (fun X n => before w X n * t X (A*n)) = K*x := by
    simp only [t,mul_sum]
    rw [I_sum u 2 (range K) (fun i X n => before w X n * F i X (A*n))
      (fun i _ => (before_unit w).bdd.mul ((hf i).bdd.comp (A*·)))]
    simp only [he,sum_const,card_range,nsmul_eq_mul]
  rw [hx] at hz
  rw [div_lt_iff₀ hp] at hK
  norm_num only [Nat.cast_ofNat] at hz
  linarith only [hz,mul_lt_mul_of_pos_left hK hk]

end RosetteSieve
#print axioms RosetteSieve.orthogonal
