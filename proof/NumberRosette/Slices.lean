module

public import NumberRosette.Drift
public import Mathlib.NumberTheory.DirichletCharacter.Bounds
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

@[expose] public section

/-! # Each residue class retains the original center
The progression may be short, and its starting point is arbitrary.
-/
open Finset Real
noncomputable section
namespace RosetteSieve
open scoped Classical

variable {L N M q a K b : ℕ}

def fee (L N M : ℕ) := (M:ℝ) * (cost L * (6*|log M-log N|+5)) / cut L N

lemma fee_nonneg (hc : 1 ≤ cut L N) (M : ℕ) : 0 ≤ fee L N M := by
  have := cost_pos L
  have : 0 < cut L N := by linarith
  unfold fee
  positivity

variable [σ : Selection]

lemma bit_mask {H m : ℕ} (hm : 0 < m) (h : m ≤ H) :
    bit L N m = mask (forbidden N L H) m := by
  rw [smooth_mask N L hm h,bit]
  by_cases e : accepts L N m
  · rw [ite_eq_left e]
    exact (ite_eq_left e).symm
  rw [ite_eq_right e]
  exact (ite_eq_right e).symm

lemma density_mask {H : ℕ} (h : N ≤ H) : density L N = mean (forbidden N L H) N := by
  unfold density mean
  congr 1
  refine sum_congr rfl fun i hi => ?_
  exact bit_mask (Nat.succ_pos i) (le_trans (mem_range.mp hi) h)

theorem slice (hl : 0 < L) (hn : 0 < N) (hc : 1 ≤ cut L N) (hm : Near L N M)
    (hq : 0 < q) (hq' : q^L ≤ N) (ha : 0 < a) (hk : K ≤ M)
    (hb : ∀ i < K, a+q*i ≤ M) :
    |∑ i ∈ range K, centeredBit L N (a+q*i)| ≤ fee L N M := by
  let H := max M N
  let P := forbidden N L H
  have hq₁ : ∀ p ∈ P, ¬ p ∣ q := by
    intro p hp hd
    exact (mem_filter.mp hp).2.2.1.not_ge ((Nat.pow_le_pow_left (Nat.le_of_dvd hq hd) _).trans hq')
  have he : ∑ i ∈ range K, centeredBit L N (a+q*i) =
      (∑ i ∈ range K, (mask P (a+q*i)-mean P M)) + (K:ℝ)*(mean P M-mean P N) := by
    have hrewrite : (K:ℝ)*(mean P M-mean P N) =
        ∑ _i ∈ range K, (mean P M-mean P N) := by simp [mul_sub]
    rw [hrewrite,← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [sub_add_sub_cancel,centeredBit,density_mask (le_max_right M N)]
    congr 1
    unfold P H
    exact bit_mask (by omega : 0 < a+q*i) ((hb i (mem_range.mp hi)).trans (le_max_left M N))
  have h₁ := centered range_prime hm.1 hq₁ ha hk hb
  have h₂ := change hl hn hc hm (own L hn) H
  have h₃ := active_cost hl hn hc hm H
  have hp : 0 < cut L N := by linarith
  rw [he,fee,le_div_iff₀ hp]
  refine (mul_le_mul_of_nonneg_right (abs_add_le _ _) hp.le).trans ?_
  rw [add_mul,abs_mul,Nat.abs_cast,mul_assoc (K:ℝ)]
  have h₄ := mul_le_mul_of_nonneg_right h₁ hp.le
  have h₅ := mul_le_mul (Nat.cast_le.mpr hk : (K:ℝ) ≤ M) h₂
    (by positivity) (Nat.cast_nonneg _)
  unfold P at *
  linarith only [h₃,h₄,h₅]

def length (q K a : ℕ) := (K+q-1-a)/q

omit σ in
theorem length_iff (hq : 0 < q) (ha : a < q) (i : ℕ) :
    i < length q K a ↔ a + q*i < K := by
  unfold length
  rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le hq, Nat.add_mul, Nat.one_mul, Nat.mul_comm i q]
  omega

omit σ in
theorem class_sum (G : ℕ → ℂ) (hq : 0 < q) (K : ℕ) :
    ∑ i ∈ range K, G i = ∑ a ∈ range q, ∑ i ∈ range (length q K a), G (a+q*i) := by
  let T := fun a => range (length q K a)
  let F := fun z : (Σ _ : ℕ, ℕ) => G (z.1+q*z.2)
  refine Eq.trans ?_ (sum_sigma (range q) T F)
  refine sum_bij' (fun i _ => ⟨i%q,i/q⟩) (fun z _ => z.1+q*z.2) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    have ha := Nat.mod_lt i hq
    exact mem_sigma.mpr ⟨mem_range.mpr ha,mem_range.mpr ((length_iff hq ha _).mpr
      (by rwa [Nat.mod_add_div,← mem_range]))⟩
  · rintro ⟨a,i⟩ h
    obtain ⟨ha,hi⟩ := mem_sigma.mp h
    exact mem_range.mpr ((length_iff hq (mem_range.mp ha) _).mp (mem_range.mp hi))
  · exact fun i _ => Nat.mod_add_div _ _
  · rintro ⟨a,i⟩ h
    have ha : a < q := mem_range.mp (mem_sigma.mp h).1
    simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha,Nat.add_mul_div_left _ _ hq,
      Nat.div_eq_of_lt ha,zero_add]
  · intro i _
    exact congrArg G (Nat.mod_add_div i q).symm

theorem periodic (hl : 0 < L) (hn : 0 < N) (hc : 1 ≤ cut L N) (hm : Near L N M)
    (hq : 0 < q) (hq' : q^L ≤ N) (χ : DirichletCharacter ℂ q)
    (hb : 0 < b) (hk : ∀ i < K, b+i ≤ M) :
    ‖∑ i ∈ range K, (centeredBit L N (b+i):ℂ)*χ (b+i : ℕ)‖ ≤ (q:ℝ) * fee L N M := by
  rw [class_sum (fun i => (centeredBit L N (b+i):ℂ)*χ (b+i : ℕ)) hq K]
  refine (norm_sum_le _ _).trans ?_
  apply le_trans _ (show (range q).card • fee L N M ≤ (q:ℝ) * fee L N M by simp)
  apply sum_le_card_nsmul
  intro a ha
  have ha' := mem_range.mp ha
  have h₁ : ∀ i < length q K a, b+a+q*i ≤ M :=
    fun i hi => by rw [Nat.add_assoc]; exact hk _ ((length_iff hq ha' _).mp hi)
  have h₂ : length q K a ≤ M := by
    by_contra! he
    have := h₁ M he
    have := Nat.le_mul_of_pos_left M hq
    omega
  have hh := slice hl hn hc hm hq hq' (show 0 < b+a by omega) h₂ h₁
  have eq (i : ℕ) : χ (b+(a+q*i) : ℕ) = χ (b+a : ℕ) := by
    simp [Nat.cast_add,Nat.cast_mul]
  simp only [eq]
  simp only [← Nat.add_assoc,← sum_mul,← Complex.ofReal_sum,norm_mul,
    Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_of_le_one_right (abs_nonneg _) (χ.norm_le_one _)).trans hh

end RosetteSieve
#print axioms RosetteSieve.periodic
