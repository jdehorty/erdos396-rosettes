module

public import NumberRosette.Count

@[expose] public section

/-! # Frozen cutoff and moving rings. No density limit is used. -/
open Finset Real
noncomputable section
namespace RosetteSieve
open scoped Classical

variable [σ : Selection]

def accepts (L N m : ℕ) : Prop := 0 < m ∧ ∀ p ∈ m.primeFactors, σ.test N p → p^L ≤ N
open scoped Classical in
def bit (L N m : ℕ) : ℝ := if accepts L N m then 1 else 0
def density (L N : ℕ) := (∑ i ∈ range N, bit L N (i+1)) / (N:ℝ)
def centeredBit (L N m : ℕ) := bit L N m - density L N

variable {L N M H T : ℕ}

theorem bit_range (L N n : ℕ) : bit L N n ∈ Set.Icc (0:ℝ) 1 := by
  unfold bit; split <;> simp

theorem density_range (L N : ℕ) : density L N ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨div_nonneg (sum_nonneg fun n _ => (bit_range L N _).1) (by positivity), ?_⟩
  apply div_le_one_of_le₀ _ (by positivity)
  simpa using sum_le_sum (s:=range N)
    (g:=fun _ => (1:ℝ)) (fun n _ => (bit_range L N (n+1)).2)

theorem center_bound (L N n : ℕ) : |centeredBit L N n| ≤ 1 := by
  obtain ⟨h₁,h₂⟩ := bit_range L N n
  obtain ⟨h₃,h₄⟩ := density_range L N
  unfold centeredBit
  rw [abs_le]
  constructor <;> linarith

theorem spin {d : ℕ} (hd : 0 < d) (hs : d^L ≤ N) (m : ℕ) :
    accepts L N (d*m) ↔ accepts L N m := by
  constructor
  · rintro ⟨h,hf⟩
    exact ⟨Nat.pos_of_mul_pos_left h,fun p hp =>
      hf p (Nat.primeFactors_mono (dvd_mul_left m d) h.ne' hp)⟩
  · rintro ⟨h,hf⟩
    refine ⟨Nat.mul_pos hd h,fun p hp ht => ?_⟩
    obtain ⟨h₁,h₂,_⟩ := Nat.mem_primeFactors.mp hp
    rcases h₁.dvd_mul.mp h₂ with hq|hq
    · exact (Nat.pow_le_pow_left (Nat.le_of_dvd hd hq) _).trans hs
    · exact hf p (Nat.mem_primeFactors.mpr ⟨h₁,hq,h.ne'⟩) ht

theorem spin_bit {d : ℕ} (hd : 0 < d) (hs : d^L ≤ N) (m : ℕ) :
    centeredBit L N (d*m) = centeredBit L N m := by
  rw [centeredBit,centeredBit,bit,bit]
  by_cases h : accepts L N m
  · rw [ite_eq_left ((spin hd hs m).mpr h),ite_eq_left h]
  rw [ite_eq_right (mt (spin hd hs m).mp h),ite_eq_right h]

def cut (L N : ℕ) : ℝ := log N / L
def cost (L : ℕ) : ℝ := 1 + log 4 * (2*(L:ℝ)+2)
omit σ in
theorem cost_pos (L : ℕ) : 0 < cost L := by unfold cost; positivity

omit σ in
theorem permitted {d : ℕ} (hl : 0 < L) (hN : 0 < N) (hd : 0 < d) :
    d^L ≤ N ↔ log d ≤ cut L N := by
  unfold cut
  rw [le_div_iff₀ (by positivity),mul_comm,← log_pow]
  rw [log_le_log_iff (by positivity : 0 < (d:ℝ)^L) (by positivity)]
  exact_mod_cast Iff.rfl

lemma range_prime (p : ℕ) (h : p ∈ forbidden N L H) : p.Prime := (mem_filter.mp h).2.1

def Near (L N M : ℕ) : Prop :=
  0 < M ∧ cut L N ≤ M ∧ log M ≤ 2 * log N

omit σ in
theorem own (L : ℕ) (hN : 0 < N) : Near L N N := by
  have hlog := log_nonneg (by exact_mod_cast hN : (1:ℝ) ≤ N)
  refine ⟨hN,?_,by linarith⟩
  by_cases h : L = 0
  · simp [cut,h]
  exact (div_le_self hlog (by exact_mod_cast Nat.pos_of_ne_zero h : (1:ℝ) ≤ L)).trans
    (log_le_self (by positivity))

omit σ in
theorem Near.between (ha : Near L N M) (hb : Near L N H) (hm : M ≤ T) (hh : T ≤ H) :
    Near L N T := ⟨ha.1.trans_le hm,ha.2.1.trans (Nat.cast_le.mpr hm),
      (log_le_log (Nat.cast_pos.mpr (ha.1.trans_le hm)) (Nat.cast_le.mpr hh)).trans hb.2.2⟩

theorem active_cost (hl : 0 < L) (hn : 0 < N) (hc : 1 ≤ cut L N) (hm : Near L N M) (H : ℕ) :
    (active (forbidden N L H) M).card * cut L N ≤ cost L * M := by
  apply count range_prime _ hc hm.1 _ hm.2.1
  · intro p hp
    exact lt_of_not_ge (fun h => (mem_filter.mp hp).2.2.1.not_ge
      ((permitted hl hn (range_prime p hp).pos).mpr h))
  · apply hm.2.2.trans_eq
    unfold cut
    field_simp

theorem step_drift (hl : 0 < L) (hn : 0 < N) (hc : 1 ≤ cut L N) (hT : Near L N T)
    (hm : 0 < M) (h : M ≤ T) (hh : T ≤ 2*M) (H : ℕ) :
    |mean (forbidden N L H) M - mean (forbidden N L H) T| * cut L N ≤ 3*cost L := by
  have ht := hT.1
  apply (mul_le_mul_of_nonneg_right (drift range_prime hm h hh)
    (by linarith : 0 ≤ cut L N)).trans
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [active_cost hl hn hc hT H]

theorem climb (hl : 0 < L) (hn : 0 < N) (hc : 1 ≤ cut L N) (hM : Near L N M)
    (H : ℕ) (k : ℕ) (hT : Near L N T) (h : M ≤ T) (hh : T ≤ 2^k*M) :
    |mean (forbidden N L H) M - mean (forbidden N L H) T| * cut L N ≤ k*(3*cost L) := by
  induction k generalizing T with
  | zero =>
    simp only [pow_zero, one_mul] at hh
    simp [h.antisymm hh]
  | succ k ih =>
    let D := min T (2^k*M)
    have h1 : M ≤ D := le_min h (Nat.le_mul_of_pos_left _ (by positivity))
    have h2 := min_le_left T (2^k*M)
    have h3 : T ≤ 2*D := by
      rw [pow_succ',mul_assoc] at hh
      unfold D; omega
    have hD := hM.between hT h1 h2
    refine (mul_le_mul_of_nonneg_right (abs_sub_le _ (mean (forbidden N L H) D) _)
      (by linarith : 0 ≤ cut L N)).trans ?_
    rw [add_mul,Nat.cast_succ,add_mul,one_mul]
    exact add_le_add (ih hD h1 (min_le_right ..)) (step_drift hl hn hc hT hD.1 h2 h3 H)

theorem change (hl : 0 < L) (hn : 0 < N) (hc : 1 ≤ cut L N) (hM : Near L N M)
    (hT : Near L N T) (H : ℕ) :
    |mean (forbidden N L H) M - mean (forbidden N L H) T| * cut L N ≤
      (2*|log M - log T| + 1)*(3*cost L) := by
  let k := ⌈2*|log M-log T|⌉₊
  have hb : (k:ℝ) ≤ 2*|log M-log T| + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hb (by have := cost_pos L; positivity))
  have ht : |log M - log T| ≤ log ((2:ℝ)^k) := by
    rw [log_pow]
    have hg := Nat.le_ceil (2*|log M-log T|)
    have h2 : 1/2 ≤ log 2 := by
      linarith [one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)]
    linarith [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α:=ℝ) k)]
  have hp := hM.1
  have hp' := hT.1
  rcases le_total M T with h|h
  · apply climb hl hn hc hM H k hT h
    have e := (abs_le.mp ht).1
    have hlog : log T ≤ log ((2:ℝ)^k*M) := by rw [log_mul (by positivity) (by positivity)]; linarith
    exact_mod_cast (log_le_log_iff (by positivity) (by positivity)).mp hlog
  rw [abs_sub_comm]
  apply climb hl hn hc hT H k hM h
  have e := (abs_le.mp ht).2
  have hlog : log M ≤ log ((2:ℝ)^k*T) := by rw [log_mul (by positivity) (by positivity)]; linarith
  exact_mod_cast (log_le_log_iff (by positivity) (by positivity)).mp hlog

end RosetteSieve
#print axioms RosetteSieve.change
