module

public import NumberRosette.Orthogonal

@[expose] public section

/-! # From full intervals to moving prefixes of any fixed progression -/
open Finset Filter Chowla.Law
open scoped Topology
noncomputable section
namespace RosetteSieve

variable {L A d : ℕ} {S : Finset ℕ}

variable [σ : Selection]

def sample (L : ℕ) (S : Finset ℕ) : Obs :=
  fun X n => ∏ i ∈ S, centeredBit L X (n+i)

lemma sample_unit (L : ℕ) (S : Finset ℕ) : UnitBound (sample L S) :=
  UnitBound.prod_shifts (f:=centeredBit L) (center_bound L) S

theorem integrate (h : ShiftDecay L) (u : Cut) (hd : 0 < d) (hs : S.Nonempty) :
    I u d (sample L S) = 0 := by
  apply tendsto_nhds_unique (tendsto_I u d (sample_unit L S).bdd)
  have he := ((h d hd S hs).const_mul (d:ℝ)).mono_left u.large
  rw [mul_zero] at he
  apply he.congr'
  filter_upwards [(eventually_gt_atTop 0).filter_mono u.large] with X hX
  rw [raw,Chowla.mean,Nat.cast_mul]
  unfold sample
  field_simp

def copy (S : Finset ℕ) (a : ℕ) := S.image (fun i => a+i)

lemma copy_value (S : Finset ℕ) (a X n : ℕ) :
    sample L (copy S a) X n = sample L S X (n+a) := by
  have hi : Set.InjOn (fun i : ℕ => a+i) (S : Set ℕ) :=
    fun _ _ _ _ e => Nat.add_left_cancel e
  simp only [sample,copy,prod_image hi,Nat.add_assoc]

omit σ in
lemma separate {T i j : ℕ} (h : ∀ a ∈ S, a < T) (hne : i ≠ j) :
    Disjoint (copy S (T*i)) (copy S (T*j)) := by
  have he (i j a : ℕ) (ha : a ∈ S) (hij : i < j) : T*i+a < T*j := by
    have hm := Nat.mul_le_mul_left T hij
    rw [Nat.mul_succ] at hm
    have := h a ha
    omega
  rw [disjoint_left]
  intro n hn hn'
  obtain ⟨a,ha,ea⟩ := mem_image.mp hn
  obtain ⟨b,hb,eb⟩ := mem_image.mp hn'
  rcases Nat.lt_or_gt_of_ne hne with e|e
  · have := he i j a ha e
    omega
  have := he j i b hb e
  omega

theorem stride (h : ShiftDecay L) (u : Cut) (w : ℕ → ℕ) (ha : 0 < A) (hs : S.Nonempty) :
    I u 2 (fun X n => before w X n * sample L S X (A*n)) = 0 := by
  let k := S.max' hs + 1
  let T := A*k
  let F := fun i => sample L (copy S (T*i))
  have wide : ∀ a ∈ S, a < T := fun a h₁ =>
    lt_of_lt_of_le (Nat.lt_succ_of_le (le_max' S _ h₁)) (Nat.le_mul_of_pos_left k ha)
  apply orthogonal (F:=F) u w ha (fun i => sample_unit _ _)
  · intro i j hij
    have hne : (copy S (T*i) ∪ copy S (T*j)).Nonempty :=
      (hs.image _).mono subset_union_left
    rw [← integrate h u (by positivity : 0 < A*2) hne]
    exact I_congr u _ (fun X n _ _ => (prod_union (separate wide hij)).symm)
  intro i
  have hunit : UnitBound (fun X n => sample L S X (A*n)) := fun X n => sample_unit _ _ _ _
  have e : T*i = A*(k*i) := Nat.mul_assoc .. 
  simpa only [F,copy_value,e,← Nat.left_distrib] using stationary u 2 w hunit (k*i)

omit σ in
lemma prefix_sum (f : ℕ → ℝ) (t b : ℕ) (ht : t ≤ b) :
    ∑ i ∈ range b, (if i+1 ≤ t then (1:ℝ) else 0)*f (i+1) =
      ∑ n ∈ Icc 1 t, f n := by
  have he : (range b).filter (fun i => i+1 ≤ t) = range t := by
    ext i
    simp only [mem_filter,mem_range]
    omega
  simp only [ite_mul,one_mul,zero_mul,← sum_filter,he]
  refine sum_bij (fun i _ => i+1) ?_ ?_ ?_ (fun i _ => rfl)
  · intro i hi
    exact mem_Icc.mpr ⟨by omega,mem_range.mp hi⟩
  · intro a _ b _ he
    omega
  intro n hn
  obtain ⟨hn₁,hn₂⟩ := mem_Icc.mp hn
  exact ⟨n-1,mem_range.mpr (by omega),by omega⟩

theorem moving (h : ShiftDecay L) (ha : 0 < A) (hs : S.Nonempty)
    (w : ℕ → ℕ) (hw : ∀ᶠ X in atTop, w X ≤ 2*X) :
    Tendsto (fun X => (∑ n ∈ Icc 1 (w X), sample L S X (A*n)) / (X:ℝ)) atTop (𝓝 0) := by
  rw [tendsto_iff_ultrafilter]
  intro U hU
  let u : Cut := ⟨U,hU⟩
  have he := tendsto_I u 2 ((before_unit w).bdd.mul ((sample_unit L S).bdd.comp (A*·)))
  rw [stride h u w ha hs] at he
  apply he.congr'
  filter_upwards [hw.filter_mono hU] with X hX
  exact congrArg (fun a => a/(X:ℝ)) (prefix_sum (fun n => sample L S X (A*n)) _ _ hX)

end RosetteSieve
#print axioms RosetteSieve.moving
