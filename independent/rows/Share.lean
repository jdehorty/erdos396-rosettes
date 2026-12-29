import Rows
open Finset Filter Real RosetteSieve RosetteSieve.Twin Core396
open scoped Classical Topology
noncomputable section
namespace RowAudit
def allowed (L X n : ℕ) := n.divisors.filter fun d => ∀ p ∈ d.primeFactors, p^L ≤ X
def slots (L X n : ℕ) := ∑ d ∈ allowed L X n, Nat.totient d
def share (L X n : ℕ) : ℝ := slots L X n / (n:ℝ)

lemma bound_slots {L X n m : ℕ} (h : allowed L X n ⊆ m.divisors) :
    slots L X n ≤ m := by
  calc
    _ ≤ ∑ d ∈ m.divisors, Nat.totient d := sum_le_sum_of_subset_of_nonneg h (by intros; omega)
    _ = m := Nat.sum_totient m

lemma share_unit (L X n : ℕ) : 0 ≤ share L X n ∧ share L X n ≤ 1 := by
  unfold share
  refine ⟨by positivity, ?_⟩
  by_cases hn : n = 0
  · simp [hn]
  rw [div_le_iff₀ (by positivity : (0:ℝ) < n),one_mul]
  exact_mod_cast bound_slots (L:=L) (X:=X) (filter_subset _ n.divisors)

lemma share_hit {L X n : ℕ} (hn : 0 < n) (h : ∀ p ∈ n.primeFactors, p^L ≤ X) :
    share L X n = 1 := by
  have he : allowed L X n = n.divisors := by
    apply filter_true_of_mem
    intro d hd p hp
    obtain ⟨pr,div,_⟩ := Nat.mem_primeFactors.mp hp
    exact h p (pr.mem_primeFactors (div.trans (Nat.mem_divisors.mp hd).1) hn.ne')
  simp only [share,slots,he,Nat.sum_totient]
  exact div_self (by positivity)

lemma share_miss {L X n p : ℕ} (hp : p ∈ n.primeFactors) (hh : X < p^L) :
    share L X n ≤ 1 / (p:ℝ) := by
  obtain ⟨pr,div,nz⟩ := Nat.mem_primeFactors.mp hp
  have pp := pr.pos
  have hsub : allowed L X n ⊆ (n/p).divisors := by
    intro d hd
    obtain ⟨hd,h⟩ := mem_filter.mp hd
    have dd := (Nat.mem_divisors.mp hd).1
    have dn : d ≠ 0 := by rintro rfl; simp_all
    have cop := pr.coprime_iff_not_dvd.mpr (show ¬p ∣ d from fun e =>
      hh.not_ge (h p (pr.mem_primeFactors e dn)))
    have pd := cop.mul_dvd_of_dvd_of_dvd div dd
    obtain ⟨k,hk⟩ := pd
    have eq : n/p = d*k := by rw [hk,mul_assoc,Nat.mul_div_cancel_left _ pp]
    exact Nat.mem_divisors.mpr ⟨by rw [eq]; exact dvd_mul_right _ _,
      (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero nz) div) pp).ne'⟩
  have h := Nat.mul_le_mul_left p (bound_slots hsub)
  rw [Nat.mul_div_cancel' div,mul_comm] at h
  rw [share, div_le_div_iff₀ (by positivity : (0:ℝ)<n) (by positivity : (0:ℝ)<p),one_mul]
  exact_mod_cast h

def paint (S : Finset ℕ) (L X n : ℕ) := ∏ i ∈ S, share L X (n+i)
lemma approx {K L X : ℕ} (hk : 0 < K) (hx : K^L ≤ X) (S : Finset ℕ) (n : ℕ) :
    |paint S L X n - word S L X n| ≤ 1/(K:ℝ) := by
  by_cases h : ∀ i ∈ S, 0 < n+i ∧ ∀ p ∈ (n+i).primeFactors, p^L ≤ X
  · have a : paint S L X n = 1 := prod_eq_one fun i hi => share_hit (h i hi).1 (h i hi).2
    have b : word S L X n = 1 := prod_eq_one fun i hi => ite_eq_left (h i hi)
    rw [a,b,sub_self,abs_zero]; positivity
  push Not at h
  obtain ⟨i,hi,h⟩ := h
  have b : word S L X n = 0 := by
    apply prod_eq_zero hi
    unfold smooth
    apply ite_eq_right
    intro he
    obtain ⟨p,hp,hgt⟩ := h he.1
    exact hgt.not_ge (he.2 p hp)
  have a : share L X (n+i) ≤ 1/(K:ℝ) := by
    by_cases hn : 0 < n+i
    · obtain ⟨p,hp,hgt⟩ := h hn
      have hkp : K ≤ p := le_of_not_gt fun e => hgt.not_ge ((Nat.pow_le_pow_left e.le _).trans hx)
      exact (share_miss hp hgt).trans (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hkp))
    · simp [share,show n+i=0 by omega]
  have nn : 0 ≤ paint S L X n := prod_nonneg fun i _ => (share_unit ..).1
  rw [b,sub_zero,abs_of_nonneg nn]
  have hh : paint S L X n ≤ ∏ j ∈ ({i} : Finset ℕ), share L X (n+j) :=
    prod_le_prod_of_subset_of_le_one₀ (singleton_subset_iff.mpr hi)
      (fun _ _ => (share_unit ..).1) (fun _ _ _ => (share_unit ..).2)
  simpa using hh.trans (by simpa using a : (∏ j ∈ ({i} : Finset ℕ), share L X (n+j)) ≤ 1/(K:ℝ))
#print axioms approx
end RowAudit
