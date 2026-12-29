import GapStrip

/-! ### Load -/
section
open Finset Filter Real RosetteSieve RosetteSieve.Twin Core396
open scoped Classical Topology
noncomputable section
namespace ShiftOne
open Chebyshev

def budget (X : ℕ) := log X + log 4

lemma budget_pos (X : ℕ) : 0 < budget X :=
  add_pos_of_nonneg_of_pos (log_natCast_nonneg _) (log_pos (by norm_num))

lemma factor_load {n X : ℕ} (hn : 0 < n) (hx : n ≤ X) :
    (∑ p ∈ X.primesLE, if p ∣ n then log p else 0) ≤ log X := by
  rw [← sum_filter]
  let S := X.primesLE.filter fun p => p ∣ n
  have hs : S ⊆ n.primeFactors := by
    intro p hp
    obtain ⟨hm,hd⟩ := mem_filter.mp hp
    exact (Nat.mem_primesLE.mp hm).2.mem_primeFactors hd hn.ne'
  have hp (p : ℕ) (h : p ∈ S) := (Nat.mem_primesLE.mp (mem_filter.mp h).1).2.pos
  have hd := (prod_dvd_prod_of_subset _ _ id hs).trans (Nat.prod_primeFactors_dvd n)
  have hle : ∏ p ∈ S, p ≤ X := (Nat.le_of_dvd hn hd).trans hx
  have hpos : 0 < ∏ p ∈ S, p := prod_pos hp
  have h := log_le_log (Nat.cast_pos.mpr hpos) (Nat.cast_le.mpr hle)
  rw [Nat.cast_prod,Real.log_prod (fun p h => (Nat.cast_pos.mpr (hp p h)).ne')] at h
  exact h

lemma average_load {X : ℕ} (hx : 0 < X) :
    (∑ p ∈ X.primesLE, log p / (p:ℝ)) ≤ budget X := by
  have h : (∑ p ∈ X.primesLE, log p * (↑(X/p):ℝ)) ≤ (X:ℝ)*log X := by
    have he (p : ℕ) : log p * (↑(X/p):ℝ) =
        ∑ i ∈ range X, if p ∣ i+1 then log p else 0 := by
      rw [← sum_filter,sum_const,nsmul_eq_mul,Nat.card_multiples,mul_comm]
    simp_rw [he]
    rw [sum_comm]
    simpa using (sum_le_sum (s:=range X) fun i hi =>
      factor_load (Nat.succ_pos i) (Nat.succ_le_of_lt (mem_range.mp hi)))
  have ht := theta_le_log4_mul_x (Nat.cast_nonneg X)
  rw [theta_eq_sum_primesLE_log] at ht
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr hx : 0 < (X:ℝ))
  rw [sum_mul]
  calc
    _ ≤ ∑ p ∈ X.primesLE, (log p * (↑(X/p):ℝ) + log p) := by
      apply sum_le_sum; intro p hp
      have he := mul_le_mul_of_nonneg_left
        (round_cost (Nat.mem_primesLE.mp hp).2.pos X).2.le (log_natCast_nonneg p)
      rw [div_mul_eq_mul_div,← mul_div_assoc] at *; linarith
    _ ≤ _ := by rw [sum_add_distrib,budget]; linarith
end ShiftOne
end
end

/-! ### Chain -/
section
open Finset Filter Real RosetteSieve RosetteSieve.Twin Core396
open scoped Classical Topology
noncomputable section
namespace ShiftOne
open Chebyshev

def appendPrime (b : Bool) (p : ℕ) (v : ℕ × ℕ) : ℕ × ℕ :=
  if b then (v.1*p,v.2) else (v.1,v.2*p)

def sizeOfPair (v : ℕ × ℕ) := v.1*v.2

lemma size_step (b : Bool) (p : ℕ) (v : ℕ × ℕ) :
    sizeOfPair (appendPrime b p v) = p * sizeOfPair v := by
  cases b <;> simp [sizeOfPair,appendPrime] <;> ring

def primeFold (X : ℕ) (f : ℕ × ℕ → ℝ) : List Bool → ℕ × ℕ → ℝ
  | [], v => f v
  | b::bs, v => ∑ p ∈ X.primesLE, (log p / budget X) * primeFold X f bs (appendPrime b p v)

lemma last_prime (X : ℕ) (b : Bool) (v : ℕ × ℕ) (hv : 0 < sizeOfPair v)
    (f : ℕ × ℕ → ℝ) (hf : ∀ w, 0 < sizeOfPair w →
      |f w| ≤ if sizeOfPair w ≤ X then (1:ℝ) else 0) :
    |primeFold X f [b] v| ≤ log 4 * (X:ℝ) / budget X / sizeOfPair v := by
  have hB := budget_pos X
  rw [primeFold]
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ p ∈ X.primesLE, if p ≤ X / sizeOfPair v then log p / budget X else 0 := by
      apply sum_le_sum; intro p hp
      have hn := div_nonneg (log_natCast_nonneg p) hB.le
      rw [primeFold,abs_mul,abs_of_nonneg hn]
      have he := hf (appendPrime b p v) (by
        rw [size_step]; exact Nat.mul_pos (Nat.mem_primesLE.mp hp).2.pos hv)
      simp only [size_step,← Nat.le_div_iff_mul_le hv] at he
      exact (mul_le_mul_of_nonneg_left he hn).trans_eq (by simp [mul_ite])
    _ ≤ _ := by
      rw [← sum_filter,← sum_div]
      have ht := theta_le_log4_mul_x (Nat.cast_nonneg (X / sizeOfPair v))
      rw [theta_eq_sum_primesLE_log] at ht
      have hs : (X.primesLE.filter fun p => p ≤ X / sizeOfPair v) ⊆
          (X / sizeOfPair v).primesLE := by
        intro p hp
        exact Nat.mem_primesLE.mpr ⟨(mem_filter.mp hp).2,
          (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2⟩
      have he := (sum_le_sum_of_subset_of_nonneg hs
        (fun p _ _ => log_natCast_nonneg p)).trans ht
      have hi := he.trans (mul_le_mul_of_nonneg_left Nat.cast_div_le
        (log_nonneg (by norm_num : (1:ℝ) ≤ 4)))
      exact (div_le_div_of_nonneg_right hi hB.le).trans_eq (by ring)
end ShiftOne
end
end

/-! ### Uniform -/
section
open Finset Filter Real RosetteSieve RosetteSieve.Twin Core396
open scoped Classical Topology
noncomputable section
namespace ShiftOne
theorem fold_bound {X : ℕ} (hx : 0 < X)
    (f : ℕ × ℕ → ℝ) (hf : ∀ w, 0 < sizeOfPair w →
      |f w| ≤ if sizeOfPair w ≤ X then (1:ℝ) else 0)
    (bs : List Bool) (hne : bs ≠ []) (v : ℕ × ℕ) (hv : 0 < sizeOfPair v) :
    |primeFold X f bs v| ≤ log 4 * (X:ℝ) / budget X / sizeOfPair v := by
  induction bs generalizing v with
  | nil => contradiction
  | cons b bs ih =>
    by_cases he : bs = []
    · subst bs; exact last_prime X b v hv f hf
    have hB := budget_pos X
    let C := log 4 * (X:ℝ) / budget X / sizeOfPair v
    have hl := log_pos (by norm_num : (1:ℝ) < 4)
    have hc : 0 ≤ C := by unfold C; positivity
    rw [primeFold]
    apply (abs_sum_le_sum_abs ..).trans
    calc
      _ ≤ ∑ p ∈ X.primesLE, (log p / (p:ℝ)) * (C / budget X) := by
        apply sum_le_sum; intro p hp
        have hs := ih he (appendPrime b p v) (by
          rw [size_step]; exact Nat.mul_pos (Nat.mem_primesLE.mp hp).2.pos hv)
        rw [size_step,Nat.cast_mul] at hs
        have hn := div_nonneg (log_natCast_nonneg p) hB.le
        rw [abs_mul,abs_of_nonneg hn]
        exact (mul_le_mul_of_nonneg_left hs hn).trans_eq (by unfold C; ring)
      _ ≤ C := by
        rw [← sum_mul]
        exact (mul_le_mul_of_nonneg_right (average_load hx) (div_nonneg hc hB.le)).trans_eq
          (by rw [mul_div_cancel₀ _ hB.ne'])
end ShiftOne
end
end

/-! ### Period -/
section
open Finset Filter Real RosetteSieve RosetteSieve.Twin Core396
open scoped Classical Topology
noncomputable section
namespace ShiftOne
def simultaneous (q r : ℕ) (v : ℕ × ℕ) (i : ℕ) : Prop :=
  v.1 ∣ q*(i+1)+1 ∧ v.2 ∣ r*(i+1)+1

def periodMain (q r K : ℕ) (v : ℕ × ℕ) : ℝ :=
  if ∃ i, simultaneous q r v i then K / (Nat.lcm v.1 v.2 : ℝ) else 0

def remainder (q r K : ℕ) (v : ℕ × ℕ) :=
  (∑ i ∈ range K, if simultaneous q r v i then (1:ℝ) else 0) - periodMain q r K v

lemma shift_iff {a t d q : ℕ} (ht : d ∣ q*(t+1)+1) (ha : d ∣ a+t) (i : ℕ) :
    d ∣ q*(i+1)+1 ↔ d ∣ a+i := by
  have hq : d.Coprime q := by
    apply Nat.Coprime.of_dvd_left ht
    apply Nat.Coprime.symm
    rw [mul_comm q]
    exact (Nat.coprime_mul_right_add_right ..).mpr (Nat.coprime_one_right q)
  have hm := Nat.modEq_zero_iff_dvd.mpr ht
  have hn := Nat.modEq_zero_iff_dvd.mpr ha
  constructor
  · intro h
    have he := (Nat.modEq_zero_iff_dvd.mpr h).trans hm.symm
    have hi := Nat.ModEq.add_right_cancel' 1
      (Nat.ModEq.cancel_left_of_coprime hq (Nat.ModEq.add_right_cancel' 1 he))
    exact Nat.modEq_zero_iff_dvd.mp ((hi.add_left a).trans hn)
  · intro h
    have he := (Nat.modEq_zero_iff_dvd.mpr h).trans hn.symm
    have hi := Nat.ModEq.add_left_cancel' a he
    exact Nat.modEq_zero_iff_dvd.mp ((((hi.add_right 1).mul_left q).add_right 1).trans hm)

lemma period_bound (q r K : ℕ) (v : ℕ × ℕ) (hv : 0 < sizeOfPair v) :
    |remainder q r K v| ≤ 1 := by
  unfold remainder periodMain
  by_cases h : ∃ i, simultaneous q r v i
  · rw [ite_eq_left h]
    obtain ⟨t,ht,hu⟩ := h
    have hd : 0 < v.1 := Nat.pos_of_ne_zero (fun e => by simp [sizeOfPair,e] at hv)
    have he : 0 < v.2 := Nat.pos_of_ne_zero (fun e => by simp [sizeOfPair,e] at hv)
    let D := Nat.lcm v.1 v.2
    have hD : 0 < D := Nat.lcm_pos hd he
    let a := D*t-t
    have ha : D ∣ a+t := by
      unfold a
      rw [Nat.sub_add_cancel (Nat.le_mul_of_pos_left t hD)]
      exact dvd_mul_right D t
    have heq (i : ℕ) : simultaneous q r v i ↔ D ∣ a+1*i := by
      rw [simultaneous,shift_iff ht ((Nat.dvd_lcm_left ..).trans ha),
        shift_iff hu ((Nat.dvd_lcm_right ..).trans ha),one_mul]
      exact ⟨fun hs => Nat.lcm_dvd hs.1 hs.2,fun hs =>
        ⟨(Nat.dvd_lcm_left ..).trans hs,(Nat.dvd_lcm_right ..).trans hs⟩⟩
    simp only [heq]
    exact one_spoke hD (Nat.coprime_one_right D) a K
  · push Not at h
    simp [h]
end ShiftOne
end
end

/-! ### Steps -/
section
open Finset Filter Real RosetteSieve RosetteSieve.Twin Core396
open scoped Classical Topology
noncomputable section
namespace ShiftOne
def component (b : Bool) (v : ℕ × ℕ) := if b then v.1 else v.2
def insertP (b : Bool) (p : ℕ) (v : ℕ × ℕ) :=
  if p ∣ component b v then v else appendPrime b p v

def spin (X : ℕ) (S : Finset ℕ) (f : ℕ × ℕ → ℝ) : List Bool → ℕ × ℕ → ℝ
  | [], v => f v
  | b::bs, v => ∑ p ∈ S, (log p / budget X) * spin X S f bs (insertP b p v)

def spokeCost (X : ℕ) (v : ℕ × ℕ) := log 4 * (X:ℝ) / budget X / sizeOfPair v
def unitCut (X : ℕ) (v : ℕ × ℕ) : ℝ := if sizeOfPair v ≤ X then 1 else 0

lemma spokeCost_nn (X : ℕ) (v : ℕ × ℕ) : 0 ≤ spokeCost X v := by
  have := budget_pos X
  have hl := log_pos (by norm_num : (1:ℝ) < 4)
  unfold spokeCost; positivity

lemma unit_nn (X : ℕ) (v : ℕ × ℕ) : 0 ≤ unitCut X v := by unfold unitCut; split <;> norm_num

lemma new_sum {X : ℕ} (hx : 0 < X) (b : Bool) (v : ℕ × ℕ) (hv : 0 < sizeOfPair v)
    {S : Finset ℕ} (hs : S ⊆ X.primesLE) {A : ℝ} (ha : 0 ≤ A) :
    (∑ p ∈ S, log p / budget X * (unitCut X (appendPrime b p v) +
        A * spokeCost X (appendPrime b p v))) ≤ (1+A)*spokeCost X v := by
  have hB := budget_pos X
  apply (sum_le_sum_of_subset_of_nonneg hs (fun p _ _ =>
    mul_nonneg (div_nonneg (log_natCast_nonneg _) hB.le)
      (add_nonneg (unit_nn ..) (mul_nonneg ha (spokeCost_nn ..))))).trans
  simp only [mul_add,add_mul,sum_add_distrib,one_mul]
  apply add_le_add
  · have h := last_prime X b v hv (unitCut X) (fun w _ => by
      rw [abs_of_nonneg (unit_nn ..)]; exact le_rfl)
    simp only [primeFold] at h
    exact (le_abs_self _).trans h
  · have he (p : ℕ) : log p / budget X * (A * spokeCost X (appendPrime b p v)) =
        (log p / (p:ℝ)) * (A * spokeCost X v / budget X) := by
      unfold spokeCost; rw [size_step,Nat.cast_mul]; ring
    simp_rw [he]
    rw [← sum_mul]
    exact (mul_le_mul_of_nonneg_right (average_load hx)
      (div_nonneg (mul_nonneg ha (spokeCost_nn ..)) hB.le)).trans_eq (mul_div_cancel₀ _ hB.ne')
end ShiftOne
end
end

/-! ### Repeat -/
section
open Finset Filter Real RosetteSieve RosetteSieve.Twin Core396
open scoped Classical Topology
noncomputable section
namespace ShiftOne
lemma old_sum {X : ℕ} (b : Bool) (v : ℕ × ℕ) (hv : 0 < sizeOfPair v)
    (hu : sizeOfPair v ≤ X) {S : Finset ℕ} (hs : S ⊆ X.primesLE) :
    (∑ p ∈ S, if p ∣ component b v then log p / budget X else 0) ≤ 1 := by
  have hB := budget_pos X
  have hd : component b v ∣ sizeOfPair v := by
    unfold sizeOfPair component; split
    · exact dvd_mul_right ..
    · exact dvd_mul_left ..
  apply le_trans _ (div_le_one_of_le₀ (show log X ≤ budget X from
    le_add_of_nonneg_right (log_pos (by norm_num : (1:ℝ)<4)).le) hB.le)
  apply le_trans _ (div_le_div_of_nonneg_right (factor_load hv hu) hB.le)
  rw [sum_div]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hs (fun p _ _ => div_nonneg
    (by split; exact log_natCast_nonneg _; exact le_rfl) hB.le))
  apply sum_le_sum; intro p _
  by_cases h : p ∣ component b v
  · simp [h,h.trans hd]
  · simp only [h,ite_false]
    exact div_nonneg (by split; exact log_natCast_nonneg _; exact le_rfl) hB.le

lemma spin_vanish {X : ℕ} {S : Finset ℕ} (hs : S ⊆ X.primesLE)
    (f : ℕ × ℕ → ℝ) (hf : ∀ w, 0 < sizeOfPair w → |f w| ≤ unitCut X w)
    (bs : List Bool) (v : ℕ × ℕ) (hu : X < sizeOfPair v) :
    spin X S f bs v = 0 := by
  induction bs generalizing v with
  | nil =>
    have he := hf v (Nat.zero_le X |>.trans_lt hu)
    simpa [spin,unitCut,hu.not_ge] using he
  | cons b bs ih =>
    rw [spin]
    apply sum_eq_zero; intro p hp
    have h : X < sizeOfPair (insertP b p v) := by
      unfold insertP; split
      · exact hu
      · rw [size_step]
        exact hu.trans_le (Nat.le_mul_of_pos_left _ (Nat.mem_primesLE.mp (hs hp)).2.pos)
    rw [ih _ h,mul_zero]
end ShiftOne
end
end

/-! ### Induction -/
section
open Finset Filter Real RosetteSieve RosetteSieve.Twin Core396
open scoped Classical Topology
noncomputable section
namespace ShiftOne
theorem spin_bound {X : ℕ} (hx : 0 < X) {S : Finset ℕ} (hs : S ⊆ X.primesLE)
    (f : ℕ × ℕ → ℝ) (hf : ∀ w, 0 < sizeOfPair w → |f w| ≤ unitCut X w)
    (bs : List Bool) (v : ℕ × ℕ) (hv : 0 < sizeOfPair v) :
    |spin X S f bs v| ≤ unitCut X v + ((2:ℝ)^bs.length-1)*spokeCost X v := by
  induction bs generalizing v with
  | nil => simpa [spin] using hf v hv
  | cons b bs ih =>
    have hB := budget_pos X
    let A := (2:ℝ)^bs.length-1
    have ha : 0 ≤ A := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
    have he : (2:ℝ)^(b::bs).length-1 = A+(1+A) := by
      rw [List.length_cons,pow_succ]; unfold A; ring
    rw [he]
    by_cases hu : sizeOfPair v ≤ X
    · let C := unitCut X v + A*spokeCost X v
      have hc : 0 ≤ C := add_nonneg (unit_nn ..) (mul_nonneg ha (spokeCost_nn ..))
      rw [spin,add_mul,← add_assoc]
      apply (abs_sum_le_sum_abs ..).trans
      apply le_trans _ (add_le_add (mul_le_of_le_one_left hc (old_sum b v hv hu hs))
        (new_sum hx b v hv hs ha))
      rw [sum_mul,← sum_add_distrib]
      apply sum_le_sum; intro p hp
      have hn := div_nonneg (log_natCast_nonneg p) hB.le
      have hpv : 0 < sizeOfPair (appendPrime b p v) := by
        rw [size_step]; exact Nat.mul_pos (Nat.mem_primesLE.mp (hs hp)).2.pos hv
      rw [abs_mul,abs_of_nonneg hn]
      unfold insertP
      split
      · exact (mul_le_mul_of_nonneg_left (ih v hv) hn).trans
          (le_add_of_nonneg_right (mul_nonneg hn
            (add_nonneg (unit_nn ..) (mul_nonneg ha (spokeCost_nn ..)))))
      · rw [zero_mul,zero_add]
        exact mul_le_mul_of_nonneg_left (ih _ hpv) hn
    · rw [spin_vanish hs f hf _ _ (lt_of_not_ge hu),abs_zero]
      exact add_nonneg (unit_nn ..) (mul_nonneg (by positivity) (spokeCost_nn ..))

theorem spin_root {X : ℕ} (hx : 0 < X) {S : Finset ℕ} (hs : S ⊆ X.primesLE)
    (f : ℕ × ℕ → ℝ) (hf : ∀ w, 0 < sizeOfPair w → |f w| ≤ unitCut X w)
    (b : Bool) (bs : List Bool) :
    |spin X S f (b::bs) (1,1)| ≤ (2:ℝ)^bs.length * (log 4 * (X:ℝ) / budget X) := by
  have hv : 0 < sizeOfPair (1,1) := by decide
  have ha : 0 ≤ (2:ℝ)^bs.length-1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
  have he := new_sum hx b (1,1) hv hs ha
  rw [add_sub_cancel,show spokeCost X (1,1) = log 4 * (X:ℝ) / budget X by
    simp [spokeCost,sizeOfPair]] at he
  rw [spin]
  apply (abs_sum_le_sum_abs ..).trans
  apply le_trans _ he
  apply sum_le_sum; intro p hp
  have hpr := (Nat.mem_primesLE.mp (hs hp)).2
  have hn := div_nonneg (log_natCast_nonneg p) (budget_pos X).le
  have hd : ¬ p ∣ component b (1,1) := by simpa [component] using hpr.not_dvd_one
  rw [abs_mul,abs_of_nonneg hn,insertP,ite_eq_right hd]
  exact mul_le_mul_of_nonneg_left (spin_bound hx hs f hf bs _
    (by rw [size_step]; exact Nat.mul_pos hpr.pos hv)) hn
end ShiftOne
end
end

/-! ### Hits -/
section
open Finset Filter Real RosetteSieve RosetteSieve.Twin Core396
open scoped Classical Topology
noncomputable section
namespace ShiftOne
def visit (q r i : ℕ) (v : ℕ × ℕ) : ℝ := if simultaneous q r v i then 1 else 0
def pulse (p n : ℕ) : ℝ := if p ∣ n then 1 else 0
def site (q r i : ℕ) (b : Bool) := (if b then q else r)*(i+1)+1
def light (X : ℕ) (S : Finset ℕ) (m : ℕ) :=
  ∑ p ∈ S, log p / budget X * pulse p m

lemma insert_dvd {p : ℕ} (hp : p.Prime) (d m : ℕ) :
    (if p ∣ d then d else d*p) ∣ m ↔ p ∣ m ∧ d ∣ m := by
  split
  · rename_i hd; exact ⟨fun h => ⟨hd.trans h,h⟩, fun h => h.2⟩
  · rename_i hd
    exact ⟨fun h => ⟨(dvd_mul_left ..).trans h,(dvd_mul_right ..).trans h⟩,
      fun h => (hp.coprime_iff_not_dvd.mpr hd).symm.mul_dvd_of_dvd_of_dvd h.2 h.1⟩

lemma visit_step {p : ℕ} (hp : p.Prime) (q r i : ℕ) (b : Bool) (v : ℕ × ℕ) :
    visit q r i (insertP b p v) = pulse p (site q r i b) * visit q r i v := by
  have he : simultaneous q r (insertP b p v) i ↔
      p ∣ site q r i b ∧ simultaneous q r v i := by
    cases b <;> simp only [insertP,component,simultaneous,appendPrime,site,
      Bool.false_eq_true,ite_true,ite_false,apply_ite Prod.fst,apply_ite Prod.snd,
      ite_self,insert_dvd hp] <;> tauto
  by_cases h : p ∣ site q r i b <;> simp [visit,pulse,he,h]

lemma spin_visit {X : ℕ} {S : Finset ℕ} (hs : S ⊆ X.primesLE)
    (q r i : ℕ) (bs : List Bool) (v : ℕ × ℕ) :
    spin X S (visit q r i) bs v =
    (bs.map fun b => light X S (site q r i b)).prod * visit q r i v := by
  induction bs generalizing v with
  | nil => simp [spin]
  | cons b bs ih =>
    rw [spin,List.map_cons,List.prod_cons,light,sum_mul,sum_mul]
    apply sum_congr rfl; intro p hp
    rw [ih,visit_step (Nat.mem_primesLE.mp (hs hp)).2]; ring
end ShiftOne
end
end

/-! ### Identity -/
section
open Finset Filter Real RosetteSieve RosetteSieve.Twin Core396
open scoped Classical Topology
noncomputable section
namespace ShiftOne
lemma spin_sum {ι : Type} (T : Finset ι) (X : ℕ) (S : Finset ℕ) (bs : List Bool)
    (v : ℕ × ℕ) (f : ι → ℕ × ℕ → ℝ) :
    spin X S (fun w => ∑ i ∈ T, f i w) bs v = ∑ i ∈ T, spin X S (f i) bs v := by
  induction bs generalizing v with
  | nil => simp [spin]
  | cons b bs ih =>
    simp only [spin,ih,mul_sum]; rw [sum_comm]

lemma spin_sub (X : ℕ) (S : Finset ℕ) (bs : List Bool)
    (v : ℕ × ℕ) (f g : ℕ × ℕ → ℝ) :
    spin X S (fun w => f w - g w) bs v = spin X S f bs v - spin X S g bs v := by
  induction bs generalizing v with
  | nil => simp [spin]
  | cons b bs ih => simp only [spin,ih,mul_sub,sum_sub_distrib]

def wordOf (j k : ℕ) := List.replicate j true ++ List.replicate k false

def rowPowers (X : ℕ) (S : Finset ℕ) (j k q r K : ℕ) :=
  ∑ i ∈ range K, light X S (q*(i+1)+1)^j * light X S (r*(i+1)+1)^k

theorem expand_row {X : ℕ} {S : Finset ℕ} (hs : S ⊆ X.primesLE)
    (j k q r K : ℕ) :
    spin X S (remainder q r K) (wordOf j k) (1,1) =
      rowPowers X S j k q r K - spin X S (periodMain q r K) (wordOf j k) (1,1) := by
  change spin X S (fun w => (∑ i ∈ range K, visit q r i w) - periodMain q r K w)
    (wordOf j k) (1,1) = _
  rw [spin_sub,spin_sum]
  congr 1
  unfold rowPowers
  apply sum_congr rfl; intro i _
  rw [spin_visit hs]
  simp [wordOf,site,List.prod_replicate,visit,simultaneous]

def overflow (X q r K : ℕ) (v : ℕ × ℕ) : ℝ :=
  if X < sizeOfPair v then remainder q r K v else 0

def residual (X : ℕ) (S : Finset ℕ) (j k q r K : ℕ) :=
  rowPowers X S j k q r K - spin X S (periodMain q r K) (wordOf j k) (1,1) -
    spin X S (overflow X q r K) (wordOf j k) (1,1)

theorem short_product {X : ℕ} (hx : 0 < X) {S : Finset ℕ} (hs : S ⊆ X.primesLE)
    (j k q r K : ℕ) (hj : 0 < j+k) :
    |residual X S j k q r K| ≤
      (2:ℝ)^(j+k-1) * (log 4 * (X:ℝ) / budget X) := by
  have hf : ∀ w, 0 < sizeOfPair w →
      |remainder q r K w - overflow X q r K w| ≤ unitCut X w := by
    intro w hw
    by_cases h : sizeOfPair w ≤ X
    · simpa [overflow,unitCut,h,not_lt.mpr h] using period_bound q r K w hw
    · simp [overflow,unitCut,h,lt_of_not_ge h]
  rw [residual,← expand_row hs,← spin_sub]
  have hl : (wordOf j k).length = j+k := by simp [wordOf]
  cases he : wordOf j k with
  | nil => rw [he,List.length_nil] at hl; omega
  | cons b bs =>
    rw [he,List.length_cons] at hl
    rw [show j+k-1 = bs.length by omega]
    exact spin_root hx hs _ hf b bs
end ShiftOne
end
end

/-! ### Limit -/
section
open Finset Filter Real RosetteSieve RosetteSieve.Twin Core396
open scoped Classical Topology
noncomputable section
namespace ShiftOne
theorem short_small (j k : ℕ) (hj : 0 < j+k) (S : ℕ → Finset ℕ)
    (hs : ∀ X, S X ⊆ X.primesLE) (q r K : ℕ → ℕ) :
    Small (fun X => residual X (S X) j k (q X) (r X) (K X)) := by
  intro ε he
  have hh := (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop
    ((2:ℝ)^(j+k-1) * log 4 / ε)
  filter_upwards [hh,eventually_gt_atTop 0] with X h hx
  have hB := budget_pos X
  have hl : (2:ℝ)^(j+k-1) * log 4 / ε ≤ budget X :=
    h.trans (le_add_of_nonneg_right (log_pos (by norm_num : (1:ℝ) < 4)).le)
  apply (short_product hx (hs X) j k (q X) (r X) (K X) hj).trans
  rw [← mul_div_assoc,div_le_iff₀ hB]
  linarith [mul_le_mul_of_nonneg_right ((div_le_iff₀ he).mp hl) (Nat.cast_nonneg (α:=ℝ) X)]

#print axioms fold_bound
#print axioms expand_row
#print axioms period_bound
#print axioms short_product
#print axioms short_small
end ShiftOne
end
end
