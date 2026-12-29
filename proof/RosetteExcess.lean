import Mathlib
/- Number Rosette counting lemmas, 28 December 2026. Private draft.
The last section proves Excess, CoreGap and H2. Only Mathlib is imported. -/

/- Source: Target.lean -/
section



/- The two propositions are copied verbatim from the private R2 proposal.
No imported proof of either proposition occurs here. -/
namespace OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R2_H2_R1_H2_R2_H2_R1_H2_R2
open Finset Filter
open scoped Topology Classical

def H1 : Prop :=
  ∀ L : ℕ, 2 ≤ L →
  let f := fun (X m : ℕ) => if 0 < m ∧ ∀ p ∈ m.primeFactors, p^L ≤ X then (1:ℝ) else 0
  ∀ (ι : Type) (s : Finset ι) (a b : ι → ℕ), (∀ i ∈ s, 0 < a i) →
    (∀ i ∈ s, ∀ j ∈ s, i ≠ j → a i * b j ≠ a j * b i) →
    ∀ lo hi : ℕ → ℕ, (∀ᶠ X : ℕ in atTop, hi X ≤ 2*X) →
    Tendsto (fun X : ℕ => ((∑ n ∈ Icc (lo X) (hi X),
        ∏ i ∈ s, f X (a i * n + b i)) -
          ((Icc (lo X) (hi X)).card : ℝ) * ((∑ m ∈ Icc 1 X, f X m) / (X:ℝ)) ^ s.card)
            / (X:ℝ)) atTop (𝓝 0)

/-- Transfer at a single depth, with no hypothesis about carries. -/
def H2 : Prop :=
  ∀ k L : ℕ, 2 ≤ L → (k+1:ℝ)*((L+1:ℝ)/2^(L-1)) < 1 →
  (let f := fun (X m : ℕ) => if 0 < m ∧ ∀ p ∈ m.primeFactors, p^L ≤ X then (1:ℝ) else 0
  ∀ (ι : Type) (s : Finset ι) (a b : ι → ℕ), (∀ i ∈ s, 0 < a i) →
    (∀ i ∈ s, ∀ j ∈ s, i ≠ j → a i * b j ≠ a j * b i) →
    ∀ lo hi : ℕ → ℕ, (∀ᶠ X : ℕ in atTop, hi X ≤ 2*X) →
    Tendsto (fun X : ℕ => ((∑ n ∈ Icc (lo X) (hi X),
        ∏ i ∈ s, f X (a i * n + b i)) -
          ((Icc (lo X) (hi X)).card : ℝ) * ((∑ m ∈ Icc 1 X, f X m) / (X:ℝ)) ^ s.card)
            / (X:ℝ)) atTop (𝓝 0)) →
  ∃ n : ℕ, n.descFactorial (k+1) ∣ n.centralBinom ∧ k < n ∧
    ∀ i ≤ k, n-i ∣ (n-i).centralBinom

end OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R2_H2_R1_H2_R2_H2_R1_H2_R2
end

/- Source: Core.lean -/
section

/-!
Number Rosette coordinates for the proposed H2 transfer.
The fold definitions and the three elementary fold lemmas are taken from
Justin Dehorty's rosette-lab/lean/Rosettes/BaseCaps.lean (local version).
The namespace is private to this experiment. No H1 or prior H2 import.
-/
namespace Core396

def capFold (c n : ℕ) : ℕ :=
  if n = 0 then 0 else Nat.findGreatest (fun k => 2 ≤ k ∧ k ∣ n) c

theorem capFold_le (c n : ℕ) : capFold c n ≤ c := by
  unfold capFold
  split_ifs
  · exact Nat.zero_le _
  · exact Nat.findGreatest_le _

theorem capFold_spec {c n : ℕ} (h : capFold c n ≠ 0) : 2 ≤ capFold c n ∧ capFold c n ∣ n := by
  unfold capFold at h ⊢
  split_ifs at h ⊢ with hn
  · exact absurd rfl h
  · exact Nat.findGreatest_of_ne_zero rfl h

theorem le_capFold {c n k : ℕ} (hn : n ≠ 0) (hk : 2 ≤ k) (hkc : k ≤ c) (hd : k ∣ n) :
    k ≤ capFold c n := by
  rw [capFold, ite_eq_right hn]
  exact Nat.le_findGreatest hkc ⟨hk, hd⟩

def capFolds (c n : ℕ) : List ℕ :=
  if _ : 1 < n ∧ ¬ n.Prime ∧ capFold c n ≠ 0 then
    capFold c n :: capFolds c (n / capFold c n)
  else []
termination_by n
decreasing_by
  rename_i h
  exact Nat.div_lt_self (by omega) (capFold_spec h.2.2).1

theorem capFolds_def (c n : ℕ) :
    capFolds c n = if 1 < n ∧ ¬ n.Prime ∧ capFold c n ≠ 0 then
      capFold c n :: capFolds c (n / capFold c n) else [] := by
  rw [capFolds]
  split_ifs <;> rfl

/-- Arithmetic completion. A terminal small prime counts once, even though
it has no hollow level. Pair = (product removed, remainder). -/
def strip (c n : ℕ) : ℕ × ℕ :=
  if _h : capFold c n = 0 then (1,n)
  else
    let y := strip c (n / capFold c n)
    (capFold c n * y.1, y.2)
termination_by n
decreasing_by
  have hn : n ≠ 0 := by intro he; simp [he, capFold] at _h
  exact Nat.div_lt_self (Nat.pos_of_ne_zero hn) (capFold_spec _h).1

def Small (c q : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ q → p ≤ c
def Rough (c t : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ t → c < p

theorem strip_spec (c n : ℕ) (hn : 0 < n) :
    (strip c n).1 * (strip c n).2 = n ∧
    Small c (strip c n).1 ∧ Rough c (strip c n).2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [strip]
    split
    · rename_i hz
      refine ⟨one_mul _, fun p hp h => ?_, fun p hp h => ?_⟩
      · exact (hp.not_dvd_one h).elim
      · by_contra! he
        have := le_capFold hn.ne' hp.two_le he h
        have := hp.two_le
        omega
    · rename_i h
      obtain ⟨h2,hd⟩ := capFold_spec h
      have ht := Nat.mul_div_cancel' hd
      have hm : 0 < n / capFold c n := Nat.div_pos (Nat.le_of_dvd hn hd) (by omega)
      obtain ⟨he,hs,hr⟩ := ih _ (Nat.div_lt_self hn h2) hm
      refine ⟨?_, fun p hp hpq => ?_, hr⟩
      · dsimp only
        rw [Nat.mul_assoc, he, ht]
      · rcases hp.dvd_mul.mp hpq with h'|h'
        · exact (Nat.le_of_dvd (by omega : 0 < capFold c n) h').trans (capFold_le c n)
        · exact hs p hp h'

/-- The arithmetic extraction agrees with all hollow folds. At the
terminal node we explicitly do one last test, including the prime case. -/
theorem strip_trace (c n : ℕ) (hn : 0 < n) :
    let f := (capFolds c n).prod
    let r := n / f
    strip c n = if capFold c r = 0 then (f,r) else (f*r,1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [capFolds_def]
    split
    · rename_i h
      obtain ⟨h2,hd⟩ := capFold_spec h.2.2
      have hm : 0 < n / capFold c n := Nat.div_pos (Nat.le_of_dvd hn hd) (by omega)
      rw [strip, dite_eq_right h.2.2, ih _ (Nat.div_lt_self hn h2) hm]
      simp only [List.prod_cons, ← Nat.div_div_eq_div_mul]
      split <;> simp [Nat.mul_assoc]
    · rename_i h
      simp only [List.prod_nil, Nat.div_one, one_mul]
      rw [strip]
      by_cases hz : capFold c n = 0
      · simp [hz]
      obtain ⟨h2,hd⟩ := capFold_spec hz
      have hp : n.Prime := by
        by_contra hnp
        exact h ⟨h2.trans (Nat.le_of_dvd hn hd),hnp,hz⟩
      have he : capFold c n = n := (hp.eq_one_or_self_of_dvd _ hd).resolve_left (by omega)
      have ho : capFold c 1 = 0 := by
        by_contra hx
        obtain ⟨ha,hb⟩ := capFold_spec hx
        have := Nat.le_of_dvd (by decide : 0 < 1) hb
        omega
      have hs : strip c 1 = (1,1) := by rw [strip, dite_eq_left ho]
      simp [he,hn.ne',hs,Nat.div_self hn]

/-- First protect the low primes, then extract through the high cap.
Restore the protected factor in the core. -/
def splitAtCaps (a b m : ℕ) : ℕ × ℕ :=
  let low := strip a m
  let high := strip b low.2
  (high.1, low.1 * high.2)

def Band (a b q : ℕ) : Prop := Rough a q ∧ Small b q
def Outside (a b t : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ t → p ≤ a ∨ b < p

theorem split_spec (a b m : ℕ) (hm : 0 < m) :
    let s := splitAtCaps a b m
    s.1 * s.2 = m ∧ Band a b s.1 ∧ Outside a b s.2 := by
  obtain ⟨e,l,r⟩ := strip_spec a m hm
  have h : 0 < (strip a m).2 := Nat.pos_of_ne_zero (by
    intro hh; rw [hh,mul_zero] at e; omega)
  obtain ⟨f,u,v⟩ := strip_spec b _ h
  unfold splitAtCaps
  dsimp only
  refine ⟨?_, ⟨fun p hp hd => r p hp ?_,u⟩, fun p hp hd => ?_⟩
  · rw [Nat.mul_left_comm, f,e]
  · rw [← f]; exact dvd_mul_of_dvd_left hd _
  · exact (hp.dvd_mul.mp hd).imp (l p hp) (v p hp)

theorem band_coprime {a b q t : ℕ} (h : Band a b q) (g : Outside a b t) :
    q.Coprime t := by
  apply Nat.coprime_of_dvd
  intro p hp hd ht
  have := h.1 p hp hd
  have := h.2 p hp hd
  rcases g p hp ht with h|h <;> omega

theorem split_unique {a b m q t : ℕ} (hm : 0 < m) (e : q*t = m)
    (h : Band a b q) (g : Outside a b t) : splitAtCaps a b m = (q,t) := by
  obtain ⟨f,u,v⟩ := split_spec a b m hm
  have eq := f.trans e.symm
  have hq : (splitAtCaps a b m).1 = q := Nat.dvd_antisymm
    ((band_coprime u g).dvd_of_dvd_mul_right (by rw [← eq]; exact dvd_mul_right _ _))
    ((band_coprime h v).dvd_of_dvd_mul_right (by rw [eq]; exact dvd_mul_right _ _))
  rw [hq] at eq
  have hpos : 0 < q := Nat.pos_of_ne_zero (by intro hx; rw [hx,zero_mul] at e; omega)
  exact Prod.ext hq (Nat.eq_of_mul_eq_mul_left hpos eq)

open scoped Classical
open Finset
/-- There is no multiplicity weight in the reindexing, for any summand. -/

theorem core_sum {R : Type*} [AddCommMonoid R] (a b X : ℕ) (w : ℕ → R) :
    ∑ m ∈ Icc 1 X, w m =
      ∑ s ∈ (Icc 1 X ×ˢ Icc 1 X).filter (fun s : ℕ × ℕ =>
        s.1*s.2 ≤ X ∧ Band a b s.1 ∧ Outside a b s.2), w (s.1*s.2) := by
  apply Finset.sum_bij' (fun m _ => splitAtCaps a b m) (fun s _ => s.1*s.2)
  · intro m hm
    obtain ⟨hl,hr⟩ := mem_Icc.mp hm
    obtain ⟨e,h,g⟩ := split_spec a b m hl
    have hpos : 0 < (splitAtCaps a b m).1 * (splitAtCaps a b m).2 := e.symm ▸ hl
    have hu : 0 < (splitAtCaps a b m).1 := Nat.pos_of_ne_zero (by intro hz; rw [hz,zero_mul] at hpos; omega)
    have hv : 0 < (splitAtCaps a b m).2 := Nat.pos_of_ne_zero (by intro hz; rw [hz,mul_zero] at hpos; omega)
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨hu,?_⟩,
      mem_Icc.mpr ⟨hv,?_⟩⟩,e.le.trans hr,h,g⟩
    · exact (Nat.le_of_dvd hpos (dvd_mul_right _ _)).trans (e.le.trans hr)
    · exact (Nat.le_of_dvd hpos (dvd_mul_left _ _)).trans (e.le.trans hr)
  · intro s hs
    simp only [mem_filter,mem_product,mem_Icc] at hs
    exact mem_Icc.mpr ⟨Nat.mul_pos hs.1.1.1 hs.1.2.1,hs.2.1⟩
  · intro m hm; exact (split_spec a b m (mem_Icc.mp hm).1).1
  · intro s hs
    simp only [mem_filter,mem_product,mem_Icc] at hs
    exact split_unique (Nat.mul_pos hs.1.1.1 hs.1.2.1) rfl hs.2.2.1 hs.2.2.2
  · intro m hm; rw [(split_spec a b m (mem_Icc.mp hm).1).1]

theorem offset_coprime {a q x : ℕ} (hq : Rough a q) (hx : 0 < x) (hxa : x ≤ a) :
    q.Coprime x := by
  apply Nat.coprime_of_dvd
  intro p hp hd h
  exact (hq p hp hd).not_ge ((Nat.le_of_dvd hx h).trans hxa)

/-- Equal rational roots on two signed neighbor rows force the same row. -/
theorem roots {a q r : ℕ} {x y : ℤ} (hq : Rough a q) (hr : Rough a r)
    (hp : 0 < q) (hx : x ≠ 0) (hy : y ≠ 0) (ha : x.natAbs ≤ a) (hb : y.natAbs ≤ a)
    (e : x * (r : ℤ) = y * (q : ℤ)) : q = r ∧ x = y := by
  have eh := congrArg Int.natAbs e
  simp only [Int.natAbs_mul, Int.natAbs_natCast] at eh
  have he : q = r := Nat.dvd_antisymm
    ((offset_coprime hq (Int.natAbs_pos.mpr hx) ha).dvd_of_dvd_mul_left
      (by rw [eh]; exact dvd_mul_left _ _))
    ((offset_coprime hr (Int.natAbs_pos.mpr hy) hb).dvd_of_dvd_mul_left
      (by rw [← eh]; exact dvd_mul_left _ _))
  subst r
  exact ⟨rfl,mul_right_cancel₀ (Int.natCast_pos.mpr hp).ne' e⟩

/-- A prime above the upper cap divides the site iff it divides the core. -/
theorem core_prime {a b m p : ℕ} (hm : 0 < m) (hp : p.Prime) (hb : b < p) :
    p ∣ m ↔ p ∣ (splitAtCaps a b m).2 := by
  obtain ⟨e,h,_⟩ := split_spec a b m hm
  exact (Iff.of_eq (congrArg (fun n => p ∣ n) e.symm)).trans
    (hp.dvd_mul.trans (or_iff_right (fun hd => hb.not_ge (h.2 p hp hd))))

/-- Position after q-fold multiplication on a circle of size d. -/
def position (d t q : ℕ) := q * (t % d) % d

theorem site_position (a b m d : ℕ) (hm : 0 < m) :
    position d (splitAtCaps a b m).2 (splitAtCaps a b m).1 = m % d := by
  rw [position, Nat.mul_mod_mod, (split_spec a b m hm).1]

theorem core_carries (a b m p J : ℕ) (hm : 0 < m) (hp : p.Prime)
    (hJ : Nat.log p (2*m) < J) :
    m.centralBinom.factorization p =
    #{j ∈ Ico 1 J | p^j ≤ 2 * position (p^j) (splitAtCaps a b m).2 (splitAtCaps a b m).1} := by
  rw [Nat.centralBinom_eq_two_mul_choose, Nat.factorization_choose hp (by omega) hJ]
  simp only [site_position a b m _ hm, show 2*m-m=m by omega, ← two_mul]

theorem no_wrap {p m i d : ℕ} (hd : 0 < d) (h : p ∣ d) (hm : p ∣ m) (hi : i < p) :
    (m+i)%d = m%d + i := by
  have ht := Nat.mod_lt m hd
  have hp := Nat.le_of_dvd (by omega : 0 < d - m%d)
    (Nat.dvd_sub h ((Nat.dvd_mod_iff h).mpr hm))
  rw [← Nat.mod_add_mod, Nat.mod_eq_of_lt (by omega : m%d+i < d)]

theorem transfer {p m i : ℕ} (hp : p.Prime) (hm : p ∣ m) (hi : i < p) :
    m.centralBinom.factorization p ≤ (m+i).centralBinom.factorization p := by
  let J := Nat.log p (2*(m+i))+1
  have hJ : Nat.log p (2*m) < J :=
    Nat.lt_succ_of_le (Nat.log_mono_right (by omega))
  rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose,
    Nat.factorization_choose hp (by omega) hJ,
    Nat.factorization_choose hp (by omega) (show Nat.log p (2*(m+i)) < J from Nat.lt_succ_self _)]
  apply card_le_card
  intro j hj
  obtain ⟨h,hc⟩ := mem_filter.mp hj
  have hj1 := (mem_Ico.mp h).1
  refine mem_filter.mpr ⟨h, ?_⟩
  rw [show 2*m-m=m by omega] at hc
  rw [show 2*(m+i)-(m+i)=m+i by omega, no_wrap (pow_pos hp.pos j)
    (dvd_pow_self p (by omega : j ≠ 0)) hm hi]
  omega

/-- Exact cap selection criterion. The same q,t can survive many caps. -/
theorem cap_iff (a b q t : ℕ) (hq : 0 < q) (ht : 0 < t) :
    splitAtCaps a b (q*t) = (q,t) ↔
      (∀ p : ℕ, p.Prime → p ∣ q → a < p ∧ p ≤ b) ∧
      (∀ p : ℕ, p.Prime → p ∣ t → a < p → b < p) := by
  constructor
  · intro he
    have hh := split_spec a b _ (Nat.mul_pos hq ht)
    rw [he] at hh
    exact ⟨fun p hp hd => ⟨hh.2.1.1 p hp hd,hh.2.1.2 p hp hd⟩,
      fun p hp hd ha => (hh.2.2 p hp hd).resolve_left ha.not_ge⟩
  · rintro ⟨h,g⟩
    refine split_unique (Nat.mul_pos hq ht) rfl
      ⟨fun p hp hd => (h p hp hd).1, fun p hp hd => (h p hp hd).2⟩ ?_
    intro p hp hd
    exact or_iff_not_imp_left.mpr (fun hn => g p hp hd (Nat.lt_of_not_ge hn))

end Core396
end

/- Source: Window.lean -/
section

namespace Core396
open Finset

/-- The carry supply computed using only rotations of the extracted core. -/
def supply (a b m p : ℕ) : ℕ :=
  let s := splitAtCaps a b m
  Finset.card ((Ico 1 (Nat.log p (2*m)+1)).filter fun j => p^j ≤ 2 * position (p^j) s.2 s.1)

theorem supply_eq (a b m p : ℕ) (hm : 0 < m) (hp : p.Prime) :
    supply a b m p = m.centralBinom.factorization p :=
  (core_carries a b m p _ hm hp (Nat.lt_succ_self _)).symm

/-- A large prime can be charged to at most one site of a window. -/
theorem unique_site {n k p i j : ℕ} (hn : k < n) (hk : k < p)
    (hi : i ≤ k) (hj : j ≤ k) (h : p ∣ n-i) (g : p ∣ n-j) : i = j := by
  rcases lt_trichotomy i j with hl|hl|hl
  · have := Nat.le_of_dvd (by omega : 0 < (n-i)-(n-j)) (Nat.dvd_sub h g)
    omega
  · exact hl
  · have := Nat.le_of_dvd (by omega : 0 < (n-j)-(n-i)) (Nat.dvd_sub g h)
    omega

/-- No assumption about existence. At a fixed endpoint these tests are
equivalent to both divisibilities of H2, for every choice of the caps. -/
def Ready (a b n k : ℕ) : Prop :=
  (∀ i ≤ k, ∀ p : ℕ, p.Prime → p ∣ n-i →
    (n-i).factorization p ≤ supply a b (n-i) p) ∧
  (∀ p ≤ k, p.Prime → (n.descFactorial (k+1)).factorization p ≤ supply a b n p)

theorem ready_iff (a b n k : ℕ) (hn : k < n) :
    Ready a b n k ↔ n.descFactorial (k+1) ∣ n.centralBinom ∧
      ∀ i ≤ k, n-i ∣ (n-i).centralBinom := by
  have hd := (Nat.descFactorial_pos.mpr hn).ne'
  have hn0 : 0 < n := by omega
  have hm (i : ℕ) (hi : i ≤ k) : 0 < n-i := by omega
  constructor
  · rintro ⟨h,g⟩
    constructor
    · apply (Nat.factorization_le_iff_dvd hd (Nat.centralBinom_ne_zero n)).mp
      intro p
      by_cases hp : p.Prime
      · by_cases hk : p ≤ k
        · rw [← supply_eq a b n p hn0 hp]; exact g p hk hp
        rw [Nat.descFactorial_eq_prod_range, Nat.factorization_prod
          (fun i hi => (hm i (Nat.le_of_lt_succ (mem_range.mp hi))).ne'), Finsupp.finsetSum_apply]
        by_cases he : ∃ i ∈ range (k+1), p ∣ n-i
        · obtain ⟨i,hi,hp'⟩ := he
          have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
          rw [sum_eq_single_of_mem i hi]
          · have hs := h i hi' p hp hp'
            rw [supply_eq a b _ p (hm i hi') hp] at hs
            have ht := transfer hp hp' (by omega : i < p)
            rw [Nat.sub_add_cancel (by omega : i ≤ n)] at ht
            exact hs.trans ht
          · intro j hj hji
            exact Nat.factorization_eq_zero_of_not_dvd (fun hj' =>
              hji (unique_site hn (Nat.lt_of_not_ge hk)
                (Nat.le_of_lt_succ (mem_range.mp hj)) hi' hj' hp'))
        · rw [sum_eq_zero (fun i hi => Nat.factorization_eq_zero_of_not_dvd
            (fun hh => he ⟨i,hi,hh⟩))]
          exact Nat.zero_le _
      · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
        exact Nat.zero_le _
    · intro i hi
      apply (Nat.factorization_le_iff_dvd (hm i hi).ne' (Nat.centralBinom_ne_zero _)).mp
      intro p
      by_cases hp : p.Prime
      · by_cases hdiv : p ∣ n-i
        · rw [← supply_eq a b _ p (hm i hi) hp]; exact h i hi p hp hdiv
        · rw [Nat.factorization_eq_zero_of_not_dvd hdiv]; exact Nat.zero_le _
      · rw [Nat.factorization_eq_zero_of_not_prime _ hp]; exact Nat.zero_le _
  · rintro ⟨h,g⟩
    constructor
    · intro i hi p hp _
      rw [supply_eq a b _ p (hm i hi) hp]
      exact (Nat.factorization_le_iff_dvd (hm i hi).ne' (Nat.centralBinom_ne_zero _)).mpr (g i hi) p
    · intro p _ hp
      rw [supply_eq a b _ p hn0 hp]
      exact (Nat.factorization_le_iff_dvd hd (Nat.centralBinom_ne_zero _)).mpr h p

end Core396
end

/- Source: Counting.lean -/
section

namespace Core396
open Finset
open scoped Classical

def sample (k L X : ℕ) : Finset ℕ :=
  (Icc (k+1) X).filter fun n => ∀ i ≤ k, ∀ p ∈ (n-i).primeFactors, p^L ≤ X

def failed (a b m : ℕ) : Prop :=
  ¬ ∀ p : ℕ, p.Prime → p ∣ m → m.factorization p ≤ supply a b m p

def shortfall (a b n k : ℕ) : Prop :=
  ¬ ∀ p ≤ k, p.Prime → (n.descFactorial (k+1)).factorization p ≤ supply a b n p

noncomputable def overlap (k L X b : ℕ) :=
  #{n ∈ sample k L X | shortfall (max k 2) b n k}

/-- Sum over multipliers and cores at a *marked site* m = n-i.
Membership in the sample is imposed at the endpoint m+i. -/
noncomputable def losses (k L X b i : ℕ) : ℕ :=
  let a := max k 2
  ∑ s ∈ (Icc 1 X ×ˢ Icc 1 X).filter (fun s : ℕ × ℕ =>
     s.1*s.2 ≤ X ∧ Band a b s.1 ∧ Outside a b s.2),
    if s.1*s.2+i ∈ sample k L X ∧ failed a b (s.1*s.2) then 1 else 0

theorem losses_eq (k L X b i : ℕ) (hi : i ≤ k) :
    losses k L X b i = #{n ∈ sample k L X | failed (max k 2) b (n-i)} := by
  let a := max k 2
  let w := fun m => if m+i ∈ sample k L X ∧ failed a b m then (1:ℕ) else 0
  refine (core_sum a b X w).symm.trans ?_
  unfold w
  rw [← card_filter]
  apply card_bij (fun m _ => m+i)
  · intro m hm
    obtain ⟨_,h,g⟩ := mem_filter.mp hm
    exact mem_filter.mpr ⟨h, by simpa using g⟩
  · intro m _ r _ h; exact Nat.add_right_cancel h
  · intro n hn
    obtain ⟨h,g⟩ := mem_filter.mp hn
    obtain ⟨hl,hu⟩ := mem_Icc.mp (mem_filter.mp h).1
    have he : n-i+i=n := by omega
    exact ⟨n-i, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩, by rwa [he],g⟩, he⟩

/-- Sufficient finite inequality. No assumption of independence. -/
theorem witness_of_gap {k L X b : ℕ}
    (gap : overlap k L X b + ∑ i ∈ range (k+1), losses k L X b i < (sample k L X).card) :
    ∃ n : ℕ, n.descFactorial (k+1) ∣ n.centralBinom ∧ k < n ∧
      ∀ i ≤ k, n-i ∣ (n-i).centralBinom := by
  let a := max k 2
  let S := sample k L X
  let T := S.filter fun n => shortfall a b n k
  let U := fun i => S.filter fun n => failed a b (n-i)
  let V := (range (k+1)).biUnion U
  have hv : V.card ≤ ∑ i ∈ range (k+1), losses k L X b i := by
    apply (card_biUnion_le).trans
    exact sum_le_sum fun i hi => (losses_eq k L X b i (Nat.le_of_lt_succ (mem_range.mp hi))).symm.le
  have ht : (T ∪ V).card < S.card :=
    lt_of_le_of_lt (card_union_le T V) (lt_of_le_of_lt (Nat.add_le_add_left hv T.card) gap)
  obtain ⟨n,hn,hnot⟩ := exists_mem_notMem_of_card_lt_card ht
  have hk := (mem_Icc.mp (mem_filter.mp hn).1).1
  have hr : Ready a b n k := by
    constructor
    · intro i hi
      by_contra h
      exact hnot (mem_union.mpr (.inr (mem_biUnion.mpr
        ⟨i,mem_range.mpr (Nat.lt_succ_of_le hi),mem_filter.mpr ⟨hn,h⟩⟩)))
    · by_contra h
      exact hnot (mem_union.mpr (.inl (mem_filter.mpr ⟨hn,h⟩)))
  obtain ⟨h,g⟩ := (ready_iff a b n k hk).mp hr
  exact ⟨n,h,hk,g⟩
end Core396
end

/- Source: Invariance.lean -/
section

namespace Core396
open Finset
open scoped Classical

/-- Passing a composite upper cap can change the spelling but never the pair.
More generally only the selected set of primes matters. -/
theorem same_band {a b c d m : ℕ} (hm : 0 < m)
    (hs : ∀ p : ℕ, p.Prime → (a < p ∧ p ≤ b ↔ c < p ∧ p ≤ d)) :
    splitAtCaps a b m = splitAtCaps c d m := by
  obtain ⟨he,hq,ht⟩ := split_spec c d m hm
  apply split_unique hm he
  · constructor
    · exact fun p hp hd => ((hs p hp).mpr ⟨hq.1 p hp hd, hq.2 p hp hd⟩).1
    · exact fun p hp hd => ((hs p hp).mpr ⟨hq.1 p hp hd, hq.2 p hp hd⟩).2
  · intro p hp hd
    by_contra! h
    obtain ⟨hc,hd'⟩ := (hs p hp).mp h
    rcases ht p hp hd with h'|h' <;> omega

theorem composite_step {a b m : ℕ} (hm : 0 < m) (hb : ¬ (b+1).Prime) :
    splitAtCaps a (b+1) m = splitAtCaps a b m := by
  apply same_band hm
  intro p hp
  have h : p ≠ b+1 := by intro he; subst p; exact hb hp
  omega

/-- Even when the pair changes, the total number of missed sites is invariant. -/
theorem losses_invariant (k L X b c i : ℕ) (hi : i ≤ k) :
    losses k L X b i = losses k L X c i := by
  rw [losses_eq k L X b i hi,losses_eq k L X c i hi]
  apply congrArg Finset.card
  apply filter_congr
  intro n hn
  have hk := (mem_Icc.mp (mem_filter.mp hn).1).1
  have hm : 0 < n-i := by omega
  unfold failed
  apply not_congr
  apply forall_congr'
  intro p
  by_cases hp : p.Prime
  · rw [supply_eq _ b _ _ hm hp,supply_eq _ c _ _ hm hp]
  · simp [hp]

theorem overlap_invariant (k L X b c : ℕ) :
    overlap k L X b = overlap k L X c := by
  unfold overlap
  apply congrArg Finset.card
  apply filter_congr
  intro n hn
  have hk := (mem_Icc.mp (mem_filter.mp hn).1).1
  have hm : 0 < n := by omega
  unfold shortfall
  apply not_congr
  apply forall_congr'
  intro p
  by_cases hp : p.Prime
  · rw [supply_eq _ b _ _ hm hp,supply_eq _ c _ _ hm hp]
  · simp [hp]

theorem count_invariant (k L X b c : ℕ) :
    overlap k L X b + ∑ i ∈ range (k+1), losses k L X b i =
      overlap k L X c + ∑ i ∈ range (k+1), losses k L X c i := by
  rw [overlap_invariant k L X b c]
  exact congrArg (_ + ·) (sum_congr rfl fun i hi =>
    losses_invariant k L X b c i (Nat.le_of_lt_succ (mem_range.mp hi)))

end Core396
#print axioms Core396.composite_step
#print axioms Core396.count_invariant
end

/- Source: Bridge.lean -/
section
namespace Core396
open Finset Filter
open scoped Topology Classical
open OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R2_H2_R1_H2_R2_H2_R1_H2_R2

/-- The sole analytic obligation left by the finite reduction.
The premise is exactly the single-depth law in the original Target. -/
def CoreGap : Prop :=
  ∀ k L : ℕ, 2 ≤ L → (k+1:ℝ)*((L+1:ℝ)/2^(L-1)) < 1 →
  (let f := fun (X m : ℕ) => if 0 < m ∧ ∀ p ∈ m.primeFactors, p^L ≤ X then (1:ℝ) else 0
  ∀ (ι : Type) (s : Finset ι) (a b : ι → ℕ), (∀ i ∈ s, 0 < a i) →
    (∀ i ∈ s, ∀ j ∈ s, i ≠ j → a i * b j ≠ a j * b i) →
    ∀ lo hi : ℕ → ℕ, (∀ᶠ X : ℕ in atTop, hi X ≤ 2*X) →
    Tendsto (fun X : ℕ => ((∑ n ∈ Icc (lo X) (hi X),
        ∏ i ∈ s, f X (a i * n + b i)) -
          ((Icc (lo X) (hi X)).card : ℝ) * ((∑ m ∈ Icc 1 X, f X m) / (X:ℝ)) ^ s.card)
            / (X:ℝ)) atTop (𝓝 0)) →
  ∃ X b : ℕ, overlap k L X b + ∑ i ∈ range (k+1), losses k L X b i < (sample k L X).card

theorem h2_of_coreGap (h : CoreGap) : H2 := by
  intro k L hl hc law
  obtain ⟨_,_,gap⟩ := h k L hl hc law
  exact witness_of_gap gap

end Core396
#print axioms Core396.h2_of_coreGap
end

/- Source: Positive.lean -/
section



/-! # A Number Rosette lower bound for the smooth fraction
Justin Dehorty's Number Rosette construction, developed with OpenAI Codex.
The lower bound is a consequence of an elementary disjoint packing and Mathlib's
Chebyshev estimates. The statement is intentionally only eventual in the cutoff.
Earlier smoothness lower bounds use the same general idea of taking products of
primes from a short range. This argument places the factors in disjoint ranges
so the represented integer uniquely determines them. -/

/- # Harmonic weight in a prime band
A log interval at a fixed depth is subdivided into factors of sixteen.
The only distribution inputs are Mathlib's elementary Chebyshev bounds. -/
open Filter Finset Real Chebyshev
noncomputable section
namespace RosettePacking

variable {a b c t : ℝ}

lemma two_bounds : 1/2 ≤ log 2 ∧ log 2 ≤ 1 := by
  constructor
  · linarith [one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)]
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

theorem lower : ∀ᶠ x : ℝ in atTop, x/4 ≤ theta x := by
  have h := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).bound
    (by norm_num : (0:ℝ) < 1/32)
  filter_upwards [h,eventually_ge_atTop 16] with x h₀ hx
  have h₁ : 1 ≤ x := by linarith
  have h₂ : 0 < x := by linarith
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (log_nonneg h₁),
      abs_of_pos (rpow_pos_of_pos h₂ _),← sqrt_eq_rpow] at h₀
  have h₃ := log_le_log (by positivity : 0 < x+2) (show x+2 ≤ 2*x by linarith)
  rw [log_mul (by norm_num) h₂.ne'] at h₃
  have h₄ := mul_le_mul_of_nonneg_left h₀ (sqrt_nonneg x)
  have h₅ := mul_le_mul_of_nonneg_left two_bounds.1 (sub_nonneg.mpr h₁)
  have h₆ : √x ≤ x := by nlinarith [sq_sqrt h₂.le]
  linarith only [h₀,h₃,h₄,h₅,h₆,hx,two_bounds.2,sq_sqrt h₂.le,theta_ge' h₁]

def primesTo (b : ℝ) := (Ioc 0 ⌊exp b⌋₊).filter Nat.Prime
def ringPrimes (a b : ℝ) := primesTo b \ primesTo a
def weight (a b : ℝ) := ∑ p ∈ ringPrimes a b, log p / (p:ℝ)
def mass (a b : ℝ) := ∑ p ∈ ringPrimes a b, (p:ℝ)⁻¹

lemma mem_to {p : ℕ} : p ∈ primesTo b ↔ p.Prime ∧ log p ≤ b := by
  rw [primesTo,mem_filter,mem_Ioc,Nat.le_floor_iff (exp_pos _).le]
  refine ⟨fun h => ⟨h.2,(log_le_iff_le_exp (Nat.cast_pos.mpr h.1.1)).mpr h.1.2⟩,?_⟩
  exact fun h => ⟨⟨h.1.pos,(log_le_iff_le_exp (Nat.cast_pos.mpr h.1.pos)).mp h.2⟩,h.1⟩

lemma mem_ring {p : ℕ} : p ∈ ringPrimes a b ↔ p.Prime ∧ a < log p ∧ log p ≤ b := by
  rw [ringPrimes,Finset.mem_sdiff,mem_to,mem_to]
  constructor
  · exact fun h => ⟨h.1.1,lt_of_not_ge fun he => h.2 ⟨h.1.1,he⟩,h.1.2⟩
  exact fun h => ⟨⟨h.1,h.2.2⟩,fun he => h.2.1.not_ge he.2⟩

lemma increase (h : a ≤ b) : primesTo a ⊆ primesTo b := by
  intro p hp
  exact mem_to.mpr ⟨(mem_to.mp hp).1,(mem_to.mp hp).2.trans h⟩

lemma split (ha : a ≤ b) (hb : b ≤ c) : weight a c = weight a b + weight b c := by
  unfold weight ringPrimes
  rw [sum_sdiff_eq_sub (increase (ha.trans hb)),sum_sdiff_eq_sub (increase ha),
    sum_sdiff_eq_sub (increase hb)]
  ring

lemma weight_pos (a b : ℝ) : 0 ≤ weight a b :=
  sum_nonneg fun p _ => div_nonneg (log_natCast_nonneg p) (by positivity)

lemma shell (ha : exp (a + log 16)/4 ≤ theta (exp (a + log 16))) :
    1/8 ≤ weight a (a+log 16) := by
  let b := a + log 16
  have hab : a ≤ b := le_add_of_nonneg_right (log_nonneg (by norm_num))
  have hθ : theta (exp b) - theta (exp a) ≤ exp b * weight a b := by
    change (∑ p ∈ primesTo b, log p) - (∑ p ∈ primesTo a, log p) ≤ _
    rw [← sum_sdiff_eq_sub (increase hab), weight, mul_sum]
    refine sum_le_sum fun p hp => ?_
    obtain ⟨hpr,_,hp'⟩ := mem_ring.mp (show p ∈ ringPrimes a b from hp)
    have h₁ : 0 < (p:ℝ) := by exact_mod_cast hpr.pos
    have h₂ := (log_le_iff_le_exp h₁).mp hp'
    rw [← mul_div_assoc,le_div_iff₀ h₁,mul_comm]
    exact mul_le_mul_of_nonneg_right h₂ (log_natCast_nonneg p)
  have h4 : log 4 ≤ 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, log_pow]; norm_num; linarith [two_bounds.2]
  have hu := (theta_le_log4_mul_x (exp_pos a).le).trans
    (mul_le_mul_of_nonneg_right h4 (exp_pos a).le)
  apply le_of_mul_le_mul_left _ (exp_pos b)
  have he : exp b = exp a * 16 := by unfold b; rw [exp_add,exp_log (by norm_num)]
  change exp b / 4 ≤ theta (exp b) at ha
  change exp b * (1/8) ≤ exp b * weight a b
  linarith only [he,hu,hθ,ha]

theorem band_weight : ∃ a₀ : ℝ, 8 ≤ a₀ ∧ ∀ a t : ℝ, a₀ ≤ a → 8 ≤ t →
    t/64 ≤ weight a (a+t) := by
  obtain ⟨a₀,ha₀⟩ := eventually_atTop.1 (tendsto_exp_atTop.eventually lower)
  refine ⟨max a₀ 8,le_max_right ..,?_⟩
  intro a t ha ht
  have h16 : 0 < log 16 := log_pos (by norm_num)
  have h16' : log 16 ≤ 4 := by
    rw [show (16:ℝ)=2^4 by norm_num,log_pow]; norm_num; linarith [two_bounds.2]
  have h (n : ℕ) : (n:ℝ)/8 ≤ weight a (a+n*log 16) := by
    induction n with
    | zero => simpa using weight_pos a a
    | succ n ih =>
      have h₁ : a ≤ a+n*log 16 := by have := Nat.cast_nonneg (α:=ℝ) n; nlinarith
      have h₂ : a+n*log 16 ≤ a+n*log 16+log 16 := by linarith
      have h₃ := shell (a:=a+n*log 16)
        (ha₀ _ ((le_max_left _ _).trans (ha.trans (h₁.trans h₂))))
      rw [Nat.cast_succ,add_mul,one_mul,← add_assoc,split h₁ h₂]
      linarith
  let n := ⌊t/log 16⌋₊
  have h₁ : (n:ℝ)*log 16 ≤ t := (le_div_iff₀ h16).mp (Nat.floor_le (by positivity))
  have h₂ : t < (n+1:ℝ)*log 16 := (div_lt_iff₀ h16).mp (Nat.lt_floor_add_one _)
  have h₃ := h n
  rw [split (b:=a+n*log 16) (le_add_of_nonneg_right (by positivity)) (by linarith)]
  linarith only [h₂,ht,h₃,weight_pos (a+n*log 16) (a+t),
    mul_le_mul_of_nonneg_left h16' (by positivity : 0 ≤ (n:ℝ)+1)]

lemma mass_lower (h : t/64 ≤ weight a (a+t)) (ht : 0 < t)
    {D : ℝ} (hD : 0 < D) (ha : a+t ≤ D*t) :
    1/(64*D) ≤ mass a (a+t) := by
  have hb : weight a (a+t) ≤ D*t*mass a (a+t) := by
    rw [weight,mass,mul_sum]
    refine sum_le_sum fun p hp => ?_
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right ((mem_ring.mp hp).2.2.trans ha) (by positivity)
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ ht
  linarith only [h,hb]

end RosettePacking
#print axioms RosettePacking.band_weight

end

/- # A disjoint family of product divisors

If X has logarithm (L+1)t, take L disjoint bands of primes with
logarithm strictly above t and L-th powers at most X. Choose one prime
per band. Every remaining cofactor is smaller than every chosen prime,
so the represented integer recovers all its choices uniquely.
-/
open Real Finset
noncomputable section
namespace RosettePacking

abbrev Picks {L : ℕ} (S : Fin L → Finset ℕ) := ∀ i, ↥(S i)
variable {L X : ℕ} {t : ℝ} {S : Fin L → Finset ℕ}

def block (v : Picks S) := ∏ i, (v i : ℕ)
def smooth (X L : ℕ) : Finset ℕ :=
  (Icc 1 X).filter fun m => ∀ p ∈ m.primeFactors, p^L ≤ X

structure Slots (X L : ℕ) (t : ℝ) (S : Fin L → Finset ℕ) : Prop where
  xpos : 0 < X
  length : 0 < L
  pos : 0 < t
  budget : log X = ((L:ℝ)+1)*t
  bounds : ∀ i, ∀ p ∈ S i, Nat.Prime p ∧ t < log p ∧ (L:ℝ)*log p ≤ log X
  unique : ∀ i j, ∀ p ∈ S i, p ∈ S j → i = j

lemma factor_mass (S : Fin L → Finset ℕ) :
    (∑ v : Picks S, (block v : ℝ)⁻¹) =
    ∏ i, ∑ p ∈ S i, (p:ℝ)⁻¹ := by
  have he (i : Fin L) : ∑ p ∈ S i, (p:ℝ)⁻¹ =
      ∑ p : ↥(S i), ((p:ℕ):ℝ)⁻¹ := by
    rw [← sum_attach,attach_eq_univ]
  simp_rw [he]
  rw [Fintype.prod_sum]
  simp only [block,Nat.cast_prod,prod_inv_distrib]

namespace Slots
variable (r : Slots X L t S)
include r

lemma block_pos (v : Picks S) : 0 < block v :=
  prod_pos (fun i _ => (r.bounds i _ (v i).property).1.pos)

lemma block_log (v : Picks S) :
    log (block v) = ∑ i, log (v i:ℕ) := by
  rw [block,Nat.cast_prod,log_prod (fun i _ =>
    Nat.cast_ne_zero.mpr (r.bounds i _ (v i).property).1.ne_zero)]

theorem sizes (v : Picks S) : (L:ℝ)*t ≤ log (block v) ∧ block v ≤ X := by
  have hl : 0 < (L:ℝ) := by exact_mod_cast r.length
  have hX := r.xpos
  constructor
  · rw [r.block_log]
    simpa using sum_le_sum (s:=univ) (f:=fun _ : Fin L => t)
      (fun i _ => (r.bounds i _ (v i).property).2.1.le)
  have hup : log (block v) ≤ log X := by
    apply le_of_mul_le_mul_left _ hl
    rw [r.block_log,mul_sum]
    simpa using sum_le_sum (s:=univ) (fun i _ => (r.bounds i _ (v i).property).2.2)
  exact Nat.cast_le.mp ((log_le_log_iff (Nat.cast_pos.mpr (r.block_pos v)) (by positivity)).mp hup)

lemma remaining (v : Picks S) {a : ℕ} (ha : a ∈ Icc 1 (X/block v)) :
    log a ≤ t ∧ block v * a ≤ X := by
  obtain ⟨hp,he⟩ := mem_Icc.mp ha
  have hd := r.block_pos v
  have hm : block v * a ≤ X := by
    rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd).mp he
  have h := log_le_log (Nat.cast_pos.mpr (Nat.mul_pos hd hp)) (Nat.cast_le.mpr hm)
  rw [Nat.cast_mul,log_mul (by positivity) (by positivity)] at h
  exact ⟨by linarith only [h,(r.sizes v).1,r.budget],hm⟩

lemma identifies (v : Picks S) {a p : ℕ} (ha : a ∈ Icc 1 (X/block v))
    (hp : p.Prime) (hd : p ∣ block v*a) :
    log p ≤ t ∨ ∃ i, p = (v i:ℕ) := by
  rcases hp.dvd_mul.mp hd with hb|hb
  · obtain ⟨i,_,h⟩ := (hp.prime.dvd_finsetProd_iff (fun i => (v i:ℕ))).mp hb
    exact Or.inr ⟨i,(Nat.prime_dvd_prime_iff_eq hp (r.bounds i _ (v i).property).1).mp h⟩
  exact Or.inl ((log_le_log (Nat.cast_pos.mpr hp.pos)
    (Nat.cast_le.mpr (Nat.le_of_dvd (mem_Icc.mp ha).1 hb))).trans (r.remaining v ha).1)

theorem valid (v : Picks S) {a : ℕ} (ha : a ∈ Icc 1 (X/block v)) :
    block v * a ∈ smooth X L := by
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos (r.block_pos v) (mem_Icc.mp ha).1,
    (r.remaining v ha).2⟩,?_⟩
  intro p hp
  obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp hp
  have hlog : (L:ℝ)*log p ≤ log X := by
    rcases r.identifies v ha hpr hd with h|⟨i,rfl⟩
    · linarith only [r.budget,r.pos,mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) L)]
    exact (r.bounds i _ (v i).property).2.2
  rw [← log_pow] at hlog
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hpr.pos
  exact_mod_cast (log_le_log_iff (by positivity) (Nat.cast_pos.mpr r.xpos)).mp hlog

theorem decode {v u : Picks S} {a b : ℕ} (_ha : a ∈ Icc 1 (X/block v))
    (hb : b ∈ Icc 1 (X/block u)) (h : block v*a=block u*b) :
    v = u ∧ a = b := by
  have he : v = u := by
    funext i
    have hpr := r.bounds i _ (v i).property
    have hd : (v i:ℕ) ∣ block u*b := by
      rw [← h]
      exact dvd_mul_of_dvd_left (dvd_prod_of_mem (fun j => (v j:ℕ)) (mem_univ i)) _
    obtain ⟨j,hj⟩ := (r.identifies u hb hpr.1 hd).resolve_left hpr.2.1.not_ge
    have hm : (v i:ℕ) ∈ S j := hj.symm ▸ (u j).property
    obtain rfl := r.unique i j _ (v i).property hm
    exact Subtype.ext hj
  subst u
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_left (r.block_pos v) h⟩

theorem count : ∑ v : Picks S, X / block v ≤ (smooth X L).card := by
  let Z := (univ : Finset (Picks S)).sigma fun v => Icc 1 (X/block v)
  let f := fun z : (Σ _ : Picks S, ℕ) => block z.1*z.2
  have hf : Set.MapsTo f (Z : Set (Σ _ : Picks S, ℕ)) (smooth X L) :=
    fun z hz => r.valid z.1 (mem_sigma.mp hz).2
  have hi : Set.InjOn f (Z : Set (Σ _ : Picks S, ℕ)) := by
    rintro ⟨v,a⟩ ha ⟨u,b⟩ hb h
    obtain ⟨rfl,rfl⟩ := r.decode (v:=v) (u:=u) (a:=a) (b:=b)
      (mem_sigma.mp ha).2 (mem_sigma.mp hb).2 h
    rfl
  have he : Z.card = ∑ v : Picks S, X/block v := by
    simp [Z,card_sigma,Nat.card_Icc]
  rw [← he]
  exact card_le_card_of_injOn f hf hi

theorem lower_fraction :
    (∏ i, ∑ p ∈ S i, (p:ℝ)⁻¹) / 2 ≤ (smooth X L).card / (X:ℝ) := by
  have hX := r.xpos
  rw [← factor_mass,div_le_div_iff₀ (by norm_num) (by positivity),sum_mul,mul_comm _ (2:ℝ)]
  have h : ((∑ v : Picks S, X/block v : ℕ):ℝ) ≤ (smooth X L).card := Nat.cast_le.mpr r.count
  rw [Nat.cast_sum] at h
  apply le_trans _ (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2))
  rw [mul_sum]
  refine sum_le_sum fun v _ => ?_
  have hd := r.block_pos v
  have hv : X ≤ 2*(X/block v)*block v := by
    have h₁ := Nat.mod_lt X hd
    have h₂ := Nat.mod_add_div X (block v)
    have h₃ := Nat.le_mul_of_pos_right (block v) (Nat.div_pos (r.sizes v).2 hd)
    rw [mul_assoc,Nat.mul_comm (X/block v)]; omega
  rw [inv_mul_eq_div,div_le_iff₀ (by positivity)]
  exact_mod_cast hv

end Slots
end RosettePacking
#print axioms RosettePacking.Slots.lower_fraction

end

/- # A positive proportion from elementary circle packing
The simple choice of constants is designed to require only the two
elementary Chebyshev inequalities, with no density limit or GRH input.
-/
open Real Finset Filter
noncomputable section
namespace RosettePacking
variable {L X : ℕ} {t : ℝ}

def start (t : ℝ) (i : Fin L) := ((L:ℝ)^2+(i.val:ℝ))*t
def choice (L : ℕ) (t : ℝ) (i : Fin L) := ringPrimes (start t i) (start t i+t)
def width (L : ℕ) := (L:ℝ)*(L+1)
def floorMass (L : ℕ) := 1/(64 * width L)
def positiveConstant (L : ℕ) := floorMass L ^ L / 2

lemma width_pos (hL : 0 < L) : 0 < width L := by unfold width; positivity
lemma floor_pos (hL : 0 < L) : 0 < floorMass L := by
  have h := width_pos hL
  unfold floorMass; positivity
theorem positive_const (hL : 0 < L) : 0 < positiveConstant L := by
  have h := floor_pos hL
  unfold positiveConstant; positivity

theorem band_top (ht : 0 < t) (i : Fin L) : start t i+t ≤ width L*t := by
  have hi : (i:ℕ)+1 ≤ L := i.isLt
  have hi' : (i.val:ℝ)+1 ≤ L := by exact_mod_cast hi
  unfold start width
  linarith only [mul_le_mul_of_nonneg_right hi' ht.le]

lemma ordered (ht : 0 < t) {i j : Fin L} (h : i < j) : start t i+t ≤ start t j := by
  have h₁ : (i:ℕ)+1 ≤ (j:ℕ) := h
  have h₂ : (i.val:ℝ)+1 ≤ (j.val:ℝ) := by exact_mod_cast h₁
  unfold start
  linarith only [mul_le_mul_of_nonneg_right h₂ ht.le]

theorem represent (hL : 0 < L) (hX : 0 < X) (ht : 0 < t)
    (hx : log X = ((L:ℝ)+1)*((L:ℝ)^2*t)) :
    Slots X L ((L:ℝ)^2*t) (choice L t) := by
  refine ⟨hX,hL,by positivity,hx,?_,?_⟩
  · intro i p hp
    obtain ⟨hpr,hl,hu⟩ := mem_ring.mp hp
    refine ⟨hpr,lt_of_le_of_lt ?_ hl,?_⟩
    · unfold start
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Nat.cast_nonneg _)) ht.le
    apply (mul_le_mul_of_nonneg_left (hu.trans (band_top ht i)) (Nat.cast_nonneg (α:=ℝ) L)).trans_eq
    rw [hx,width]; ring
  intro i j p hi hj
  obtain ⟨_,hi₁,hi₂⟩ := mem_ring.mp hi
  obtain ⟨_,hj₁,hj₂⟩ := mem_ring.mp hj
  rcases lt_trichotomy i j with h|h|h
  · exact False.elim (hj₁.not_ge (hi₂.trans (ordered ht h)))
  · exact h
  exact False.elim (hi₁.not_ge (hj₂.trans (ordered ht h)))

lemma constant_lower {ι : Type} (s : Finset ι) {r : ℝ} {f : ι → ℝ} (hr : 0 < r)
    (hf : ∀ i, r ≤ f i) : r^s.card ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi,pow_succ',prod_insert hi]
    exact mul_le_mul (hf i) ih (by positivity) (hr.le.trans (hf i))

theorem lower_bound (hL : 0 < L) :
    ∀ᶠ X : ℕ in atTop, positiveConstant L ≤ (smooth X L).card / (X:ℝ) := by
  have h₀ : (1:ℝ) ≤ L := by exact_mod_cast hL
  have hl := zero_lt_one.trans_le h₀
  obtain ⟨a₀,ha,hband⟩ := band_weight
  let C := (L:ℝ)^2*(L+1)
  have hC : 0 < C := by unfold C; positivity
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
      (a₀*C)] with X hX hx
  let t := log X / C
  have h₁ : a₀ ≤ t := (le_div_iff₀ hC).mpr hx
  have ht : 0 < t := by linarith
  have h₂ : log X = ((L:ℝ)+1)*((L:ℝ)^2*t) := by
    rw [show ((L:ℝ)+1)*((L:ℝ)^2*t) = C*t by unfold C; ring]
    exact (mul_div_cancel₀ _ hC.ne').symm
  have hh := (represent hL hX ht h₂).lower_fraction
  apply le_trans _ hh
  unfold positiveConstant
  apply div_le_div_of_nonneg_right _ (by norm_num)
  refine le_trans (b:=floorMass L ^ (univ : Finset (Fin L)).card) (by simp) ?_
  apply constant_lower _ (floor_pos hL)
  intro i
  have hi : a₀ ≤ start t i := by
    apply h₁.trans
    unfold start
    apply le_mul_of_one_le_left ht.le
    exact le_add_of_le_of_nonneg (one_le_pow₀ h₀) (Nat.cast_nonneg _)
  exact mass_lower (hband _ _ hi (ha.trans h₁)) ht (width_pos hL) (band_top ht i)

end RosettePacking
#print axioms RosettePacking.lower_bound

end

open Filter Finset
theorem RosettePacking.smooth_lower (L : ℕ) (hL : 0 < L) :
    ∀ᶠ X : ℕ in atTop, ((1 : ℝ)/(64*(L*(L+1:ℝ))))^L/2 ≤
      (((Icc 1 X).filter (fun m => ∀ p ∈ m.primeFactors, p^L ≤ X)).card:ℝ)/X :=
  RosettePacking.lower_bound hL

#print axioms RosettePacking.smooth_lower
end

/- Source: Words.lean -/
section

/-!
One angle produces a word of lower-half decisions, one bit per dilation.
A word is specified by a single left endpoint. The compression holds even
at ties. The number of words is polynomial for a fixed number of angles.
-/
open Finset
noncomputable section
namespace RosetteWords

def lower (x : ℝ) (q : ℕ) : Prop := ⌊2 * (q:ℝ) * x⌋₊ % 2 = 0

def word (S : Finset ℕ) (x : ℝ) : Finset ℕ := by
  classical exact S.filter (lower x)

def joint {d : ℕ} (S : Finset ℕ) (x : Fin d → ℝ) : Finset ℕ := by
  classical exact S.filter (fun q => ∀ i, lower (x i) q)

theorem leftEnd {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1) (S : Finset ℕ)
    (hp : ∀ q ∈ S, 0 < q) (hne : S.Nonempty) :
    ∃ a ∈ S, ∃ b : ℕ, b < 2*a ∧
      ∀ q ∈ S, ⌊2*(q:ℝ)*x⌋₊ = ⌊2*(q:ℝ)*((b:ℝ)/(2*a))⌋₊ := by
  let L (q : ℕ) := (⌊2*(q:ℝ)*x⌋₊ : ℝ)/(2*q)
  obtain ⟨a,ha,hmax⟩ := S.exists_max_image L hne
  have hpos (q : ℕ) (hq : q ∈ S) : 0 < 2 * (q:ℝ) := by
    have := hp q hq
    positivity
  have hax : L a ≤ x := by
    apply (div_le_iff₀ (hpos a ha)).mpr
    rw [mul_comm x]
    exact Nat.floor_le (by positivity)
  refine ⟨a, ha, ⌊2*(a:ℝ)*x⌋₊, ?_, ?_⟩
  · rw [Nat.floor_lt (by positivity)]
    push_cast
    exact (mul_lt_iff_lt_one_right (hpos a ha)).mpr hx'
  · intro q hq
    apply le_antisymm
    · apply Nat.le_floor
      exact (div_le_iff₀ (hpos q hq)).mp (hmax q hq) |>.trans_eq (mul_comm _ _)
    · exact Nat.floor_mono (mul_le_mul_of_nonneg_left hax (hpos q hq).le)

/-- Pack the 2a endpoints for each a into a Q by Q+1 rectangle. -/
def angle {Q : ℕ} (c : Fin Q × Fin (Q+1)) : ℝ :=
  if c.2.val ≤ c.1.val then (c.2.val:ℝ)/(2*(c.1.val+1:ℝ))
  else ((c.1.val+c.2.val:ℕ):ℝ)/(2*(c.2.val:ℝ))

theorem pack {a b Q : ℕ} (ha : 0 < a) (he : a ≤ Q) (hb : b < 2*a) :
    ∃ c : Fin Q × Fin (Q+1), angle c = (b:ℝ)/(2*a) := by
  by_cases h : b < a
  · refine ⟨(⟨a-1, by omega⟩,⟨b, by omega⟩), ?_⟩
    have eq : ((a-1:ℕ):ℝ)+1 = a := by exact_mod_cast Nat.sub_add_cancel ha
    simp only [angle, ite_eq_left (show b ≤ a-1 by omega), eq]
  · refine ⟨(⟨b-a, by omega⟩,⟨a, by omega⟩), ?_⟩
    simp only [angle, ite_eq_right (show ¬a ≤ b-a by omega), Nat.sub_add_cancel (le_of_not_gt h)]

/-- Candidate words for d circles using a finite table of rational endpoints. -/
def library (S : Finset ℕ) (Q d : ℕ) : Finset (Finset ℕ) := by
  classical
  exact Finset.univ.image (fun c : Fin d → Fin Q × Fin (Q+1) =>
    joint S (fun i => angle (c i)))

theorem librarySize (S : Finset ℕ) (Q d : ℕ) :
    #(library S Q d) ≤ (Q * (Q+1)) ^ d := by
  unfold library
  exact card_image_le.trans (by simp)

theorem compress {Q d : ℕ} {S : Finset ℕ} (hs : ∀ q ∈ S, 0 < q ∧ q ≤ Q)
    (hne : S.Nonempty) (x : Fin d → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i < 1) :
    joint S x ∈ library S Q d := by
  classical
  have aux (i : Fin d) : ∃ c : Fin Q × Fin (Q+1), ∀ q ∈ S,
      (lower (x i) q ↔ lower (angle c) q) := by
    obtain ⟨a,ha,b,hb,H⟩ := leftEnd (hx i).1 (hx i).2 S (fun q h => (hs q h).1) hne
    obtain ⟨c,hc⟩ := pack (hs a ha).1 (hs a ha).2 hb
    refine ⟨c, fun q h => ?_⟩
    simp only [lower, hc, H q h]
  choose c hc using aux
  refine Finset.mem_image.mpr ⟨c, Finset.mem_univ _, ?_⟩
  ext q
  simp only [joint, mem_filter]
  exact and_congr_right fun h => forall_congr' (fun i => (hc i q h).symm)

/-- The bit actually used by Kummer. No rounding or statistical model. -/
theorem lower_iff (q m u : ℕ) (hu : 0 < u) :
    lower ((m:ℝ)/u) q ↔ 2 * (q*m % u) < u := by
  unfold lower
  rw [← mul_div_assoc, ← Nat.cast_ofNat (R:=ℝ) (n:=2), ← Nat.cast_mul, ← Nat.cast_mul,
      Nat.floor_div_eq_div, Nat.mul_assoc, ← Nat.mod_mul_right_div_self,
      Nat.mul_comm u 2, Nat.mul_mod_mul_left, Nat.div_eq_zero_iff]
  simp [hu.ne']

end RosetteWords
#print axioms RosetteWords.lower_iff
#print axioms RosetteWords.compress
#print axioms RosetteWords.librarySize
end
end

/- Source: PairCells.lean -/
section

/-!
For two coprime odd dilations q,r, divide the circle into 2qr half-open
cells. Exactly (qr+1)/2 of them miss both upper semicircles.
-/
open Finset
namespace RosetteWords

def both (q r : ℕ) : Finset ℕ :=
  (range (2*(q*r))).filter fun i => i % (2*q) < q ∧ i % (2*r) < r

private theorem splitCell (i q : ℕ) :
    i % (2*q) = 2*(i/2 % q) + i%2 := by
  have h := Nat.div_add_mod (i % (2*q)) 2
  rw [Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod] at h
  exact h.symm

private theorem bit {i e : ℕ} (q : ℕ) (h : i%2 = e) :
    i % (2*q) < q ↔ i/2%q < (q+1-e)/2 := by
  rw [splitCell]; omega

private theorem parity {q r : ℕ} (h : Nat.Coprime q r) (hq : 0 < q) (hr : 0 < r)
    (e : ℕ) (he : e < 2) :
    #{i ∈ both q r | i % 2 = e} = (q+1-e)/2 * ((r+1-e)/2) := by
  let A := (range ((q+1-e)/2)) ×ˢ (range ((r+1-e)/2))
  have size : #A = (q+1-e)/2 * ((r+1-e)/2) := by simp [A]
  rw [← size]
  apply card_bij (fun i _ => (i/2%q, i/2%r))
  · intro i hi
    simp only [both, mem_filter, mem_range] at hi
    simp only [A, mem_product, mem_range]
    exact ⟨(bit q hi.2).mp hi.1.2.1, (bit r hi.2).mp hi.1.2.2⟩
  · intro i hi j hj eq
    simp only [both, mem_filter, mem_range] at hi hj
    simp only [Prod.mk.injEq] at eq
    have hmod : i/2 ≡ j/2 [MOD q*r] := (Nat.modEq_and_modEq_iff_modEq_mul h).mp eq
    have : i/2 = j/2 := hmod.eq_of_lt_of_lt (by omega) (by omega)
    omega
  · rintro ⟨x,y⟩ hxy
    simp only [A, mem_product, mem_range] at hxy
    let c : ℕ := (Nat.chineseRemainder h x y).val
    have hc : c < q*r := Nat.chineseRemainder_lt_mul h x y hq.ne' hr.ne'
    have h1 : c%q = x := Eq.trans (Nat.chineseRemainder h x y).property.1
      (Nat.mod_eq_of_lt (show x < q by omega))
    have h2 : c%r = y := Eq.trans (Nat.chineseRemainder h x y).property.2
      (Nat.mod_eq_of_lt (show y < r by omega))
    have hm : (2*c+e)%2 = e := by omega
    have hdiv : (2*c+e)/2 = c := by omega
    refine ⟨2*c+e, ?_, ?_⟩
    · simp only [both, mem_filter, mem_range, bit q hm, bit r hm, hdiv, h1, h2, hm]
      exact ⟨⟨by omega, hxy⟩, trivial⟩
    · simp only [hdiv, h1, h2]

theorem pairCells {q r : ℕ} (h : Nat.Coprime q r) (hq : q%2=1) (hr : r%2=1) :
    2 * #(both q r) = q*r+1 := by
  have hp : 0 < q := by omega
  have hp' : 0 < r := by omega
  have h0 := parity h hp hp' 0 (by decide)
  have h1 := parity h hp hp' 1 (by decide)
  have hs := card_filter_add_card_filter_not (s:=both q r) (fun i => i%2 = 0)
  have eq : {i ∈ both q r | ¬ i%2 = 0} = {i ∈ both q r | i%2 = 1} := by
    ext i
    simp only [mem_filter]
    exact and_congr_right fun _ => by omega
  rw [← hs, eq, h0, h1]
  obtain ⟨x,hx⟩ : ∃ x : ℕ, q=2*x+1 := ⟨q/2,by omega⟩
  obtain ⟨y,hy⟩ : ∃ y : ℕ, r=2*y+1 := ⟨r/2,by omega⟩
  rw [show (q+1-0)/2 = x+1 by omega, show (r+1-0)/2 = y+1 by omega,
      show (q+1-1)/2 = x by omega, show (r+1-1)/2 = y by omega, hx, hy]
  ring

end RosetteWords
#print axioms RosetteWords.pairCells
end

/- Source: Selection.lean -/
section

/-!
A choice of the whole carry word is allowed to depend on the entire
sample. A single exponential moment bound for each fixed word suffices.
-/
noncomputable section
open Finset Real
namespace RosetteWords

/-- Intersect a mask with a consecutive interval of dilation indices. -/
def clipped (S : Finset ℕ) (Q d : ℕ) : Finset (Finset ℕ) :=
  ((library S Q d) ×ˢ (range (Q+1) ×ˢ range (Q+1))).image
    (fun u => u.1 ∩ Icc u.2.1 u.2.2)

theorem clippedSize (S : Finset ℕ) (Q d : ℕ) :
    #(clipped S Q d) ≤ (Q * (Q+1))^d * ((Q+1)*(Q+1)) := by
  unfold clipped
  refine card_image_le.trans ?_
  simp only [card_product, card_range]
  exact Nat.mul_le_mul_right _ (librarySize _ _ _)

theorem clippedMem {Q d a b : ℕ} {S : Finset ℕ} (hs : ∀ q ∈ S, 0 < q ∧ q ≤ Q)
    (hne : S.Nonempty) (x : Fin d → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i < 1)
    (ha : a ≤ Q) (hb : b ≤ Q) :
    joint S x ∩ Icc a b ∈ clipped S Q d := by
  exact mem_image.mpr ⟨(joint S x, a, b), mem_product.mpr ⟨compress hs hne x hx,
    mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ha),mem_range.mpr (Nat.lt_succ_of_le hb)⟩⟩, rfl⟩

variable {T : Type*}

/-- No independence condition between the selector and the array of scores. -/
theorem selection (I : Finset T) (W : Finset (Finset ℕ)) (A : T → Finset ℕ)
    (f : T → ℕ → ℝ) (lam u B : ℝ) (hl : 0 < lam)
    (ha : ∀ t ∈ I, A t ∈ W)
    (hm : ∀ w ∈ W, ∑ t ∈ I, exp (lam * (∑ q ∈ w, f t q)) ≤ B) :
    (∑ t ∈ I, ∑ q ∈ A t, f t q) ≤
      I.card * u + exp (-(lam*u)) / lam * (W.card * B) := by
  let g (t : T) (w : Finset ℕ) := exp (lam * (∑ q ∈ w, f t q))
  have hl' : 0 < exp (-(lam*u)) / lam := by positivity
  have aux (t : T) (ht : t ∈ I) :
      (∑ q ∈ A t, f t q) ≤ u + exp (-(lam*u)) / lam * (∑ w ∈ W, g t w) := by
    have h := Real.add_one_le_exp (-(lam*u) + lam * (∑ q ∈ A t, f t q))
    rw [Real.exp_add] at h
    have hg : g t (A t) ≤ ∑ w ∈ W, g t w :=
      single_le_sum (f := g t) (fun w _ => (Real.exp_pos _).le) (ha t ht)
    apply le_trans _ (add_le_add_right (mul_le_mul_of_nonneg_left hg hl'.le) u)
    unfold g
    field_simp
    rw [mul_comm lam u, mul_comm lam (∑ q ∈ A t, f t q)] at h
    linarith
  apply (sum_le_sum aux).trans
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, sum_comm]
  gcongr
  exact (sum_le_sum hm).trans (by simp)

end RosetteWords
#print axioms RosetteWords.selection
#print axioms RosetteWords.clippedSize
#print axioms RosetteWords.clippedMem
end
end

/- Source: Local.lean -/
section
open Finset Filter
open scoped Classical Topology
noncomputable section
namespace Core396
def Law (L : ℕ) : Prop :=
  (let f := fun (X m : ℕ) => if 0 < m ∧ ∀ p ∈ m.primeFactors, p^L ≤ X then (1:ℝ) else 0
  ∀ (ι : Type) (s : Finset ι) (a b : ι → ℕ), (∀ i ∈ s, 0 < a i) →
    (∀ i ∈ s, ∀ j ∈ s, i ≠ j → a i * b j ≠ a j * b i) →
    ∀ lo hi : ℕ → ℕ, (∀ᶠ X : ℕ in atTop, hi X ≤ 2*X) →
    Tendsto (fun X : ℕ => ((∑ n ∈ Icc (lo X) (hi X),
        ∏ i ∈ s, f X (a i * n + b i)) -
          ((Icc (lo X) (hi X)).card : ℝ) * ((∑ m ∈ Icc 1 X, f X m) / (X:ℝ)) ^ s.card)
            / (X:ℝ)) atTop (𝓝 0))

def bit (L X m : ℕ) : ℝ :=
  if 0 < m ∧ ∀ p ∈ m.primeFactors, p^L ≤ X then 1 else 0
end Core396
end
end

/- Source: Density.lean -/
section

open Finset Filter
open scoped Classical Topology
noncomputable section
namespace Core396
def beta (L X : ℕ) := (∑ m ∈ Icc 1 X, bit L X m) / (X:ℝ)
def price (L : ℕ) := (L+1:ℝ)/2^(L-1)
def mass (k L : ℕ) := (RosettePacking.positiveConstant L)^(k+1)/4

theorem beta_pos {L : ℕ} (hl : 2 ≤ L) :
    ∀ᶠ X in atTop, RosettePacking.positiveConstant L ≤ beta L X := by
  filter_upwards [RosettePacking.lower_bound (show 0 < L by omega)] with X h
  have e : RosettePacking.smooth X L = (Icc 1 X).filter (fun m =>
      0 < m ∧ ∀ p ∈ m.primeFactors, p^L ≤ X) := by
    ext m
    simp only [RosettePacking.smooth,mem_filter,mem_Icc]
    have : 1 ≤ m ↔ 0 < m := Iff.rfl; tauto
  rw [e,card_filter] at h
  push_cast at h
  exact h

theorem windows (k L X : ℕ) :
    (∑ m ∈ Icc 1 (X-k), ∏ j ∈ range (k+1), bit L X (1*m+j)) =
      ((sample k L X).card:ℝ) := by
  let good := fun m : ℕ => ∀ j ∈ range (k+1),
    0 < m+j ∧ ∀ p ∈ (m+j).primeFactors, p^L ≤ X
  have h : #((Icc 1 (X-k)).filter good) = (sample k L X).card := by
    apply card_bij (fun m _ => m+k)
    · intro m hm
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hm
      obtain ⟨hl,hu⟩ := mem_Icc.mp h₁
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩
      intro i hi
      rw [show m+k-i=m+(k-i) by omega]
      exact (h₂ (k-i) (mem_range.mpr (by omega))).2
    · intro m _ n _ h; omega
    · intro n hn
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hn
      obtain ⟨hl,hu⟩ := mem_Icc.mp h₁
      refine ⟨n-k,mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩,by omega⟩
      intro j hj
      have := mem_range.mp hj
      refine ⟨by omega,?_⟩
      rw [show n-k+j=n-(k-j) by omega]
      exact h₂ (k-j) (by omega)
  rw [← h,card_filter]
  push_cast
  apply sum_congr rfl
  intro m _
  simp only [one_mul,bit,prod_boole]

theorem sample_floor {L : ℕ} (hl : 2 ≤ L) (h : Law L) (k : ℕ) :
    0 < mass k L ∧ ∀ᶠ X in atTop, mass k L * X ≤ ((sample k L X).card:ℝ) := by
  have hp := RosettePacking.positive_const (show 0 < L by omega)
  have hm : 0 < mass k L := by unfold mass; positivity
  refine ⟨hm,?_⟩
  have ht := h ℕ (range (k+1)) (fun _ => 1) id
    (fun _ _ => Nat.one_pos) (fun i _ j _ hn => by simpa using hn.symm)
    (fun _ => 1) (fun X => X-k) (Eventually.of_forall fun X => by omega)
  change Tendsto (fun X => ((∑ m ∈ Icc 1 (X-k), ∏ j ∈ range (k+1), bit L X (1*m+j))
    - (((Icc 1 (X-k)).card:ℝ) * (beta L X)^(range (k+1)).card))/(X:ℝ)) atTop (𝓝 0) at ht
  filter_upwards [ht.eventually (lt_mem_nhds (neg_lt_zero.mpr hm)),
    beta_pos hl, eventually_gt_atTop (2*k)] with X hX hx hk
  have hx' : 0 < X := by omega
  simp only [windows,Nat.card_Icc,Nat.add_sub_cancel,card_range] at hX
  rw [lt_div_iff₀ (by positivity)] at hX
  have hh : (X:ℝ) ≤ 2*((X-k:ℕ):ℝ) := by exact_mod_cast (show X ≤ 2*(X-k) by omega)
  have he := mul_le_mul hh (pow_le_pow_left₀ hp.le hx (k+1))
    (by positivity) (by positivity)
  unfold mass at *
  linarith
end Core396
end
end

/- Source: Peel.lean -/
section

/-! One prime layer only. A row gets exactly the multipliers in an interval. -/
namespace Core396
open Finset
def primes (a b : ℕ) := (Ioc a b).filter Nat.Prime
def top (a b m : ℕ) := ((primes a b).filter (· ∣ m)).sup id

theorem top_le {a b m c : ℕ} :
    top a b m ≤ c ↔ ∀ q ∈ primes a b, q ∣ m → q ≤ c := by
  simp [top]

theorem top_mem {a b m : ℕ} (h : top a b m ≠ 0) :
    top a b m ∈ primes a b ∧ top a b m ∣ m := by
  let S := (primes a b).filter (· ∣ m)
  have hn : S.Nonempty := by
    by_contra he
    have hz := not_nonempty_iff_eq_empty.mp he
    apply h
    change S.sup id = 0
    rw [hz,sup_empty]; rfl
  obtain ⟨q,hq,he⟩ := exists_mem_eq_sup S hn id
  change S.sup id ∈ primes a b ∧ S.sup id ∣ m
  rw [he]
  exact mem_filter.mp hq

theorem peel {a b q t : ℕ} (hq : q ∈ primes a b) :
    top a b (q*t) = q ↔ top a b t ≤ q := by
  constructor
  · intro h
    exact top_le.mpr fun r hr hd => top_le.mp h.le r hr (dvd_mul_of_dvd_right hd _)
  · intro h
    apply le_antisymm _ (top_le.mp (le_refl _) q hq (dvd_mul_right _ _))
    apply top_le.mpr
    intro r hr hd
    have hp := (mem_filter.mp hr).2
    rcases hp.dvd_mul.mp hd with he|he
    · exact Nat.le_of_dvd (mem_filter.mp hq).2.pos he
    · exact top_le.mp h r hr he

def row (a b X t : ℕ) :=
  primes a b ∩ Icc (top a b t) (X/t)

theorem row_iff {a b X t q : ℕ} (ht : 0 < t) :
    q ∈ row a b X t ↔ q ∈ primes a b ∧ top a b (q*t) = q ∧ q*t ≤ X := by
  rw [row,mem_inter,mem_Icc,Nat.le_div_iff_mul_le ht]
  exact and_congr_right fun h => by rw [peel h]

/-- Repeated factors are retained. Each eligible site appears once. -/
theorem peel_sum {R : Type*} [AddCommMonoid R] (a b X : ℕ) (w : ℕ → R) :
    (∑ m ∈ (Icc 1 X).filter (fun m => top a b m ≠ 0), w m) =
      ∑ t ∈ Icc 1 X, ∑ q ∈ row a b X t, w (q*t) := by
  rw [sum_sigma']
  symm
  apply sum_bij (fun s _ => s.2 * s.1)
  · rintro ⟨t,q⟩ hs
    obtain ⟨h,hq⟩ := mem_sigma.mp hs
    have ht := (mem_Icc.mp h).1
    obtain ⟨hp,he,hx⟩ := (row_iff ht).mp hq
    have hp' := (mem_filter.mp hp).2.pos
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hp' ht,hx⟩,by change top a b (q*t) ≠ 0; rw [he]; exact hp'.ne'⟩
  · rintro ⟨t,q⟩ hs ⟨u,r⟩ hr e
    obtain ⟨h,hq⟩ := mem_sigma.mp hs
    obtain ⟨g,gr⟩ := mem_sigma.mp hr
    obtain ⟨hp,he,_⟩ := (row_iff (mem_Icc.mp h).1).mp hq
    obtain ⟨_,hf,_⟩ := (row_iff (mem_Icc.mp g).1).mp gr
    change q*t = r*u at e
    have eq : q = r := he.symm.trans ((congrArg (top a b) e).trans hf)
    subst r
    have htu := Nat.eq_of_mul_eq_mul_left (mem_filter.mp hp).2.pos e
    subst u; rfl
  · intro m hm
    obtain ⟨h,hne⟩ := mem_filter.mp hm
    obtain ⟨hl,hu⟩ := mem_Icc.mp h
    obtain ⟨hp,hd⟩ := top_mem hne
    let q := top a b m
    have he : q*(m/q) = m := Nat.mul_div_cancel' hd
    have ht : 0 < m/q := Nat.div_pos (Nat.le_of_dvd hl hd) (Nat.pos_of_ne_zero hne)
    refine ⟨⟨m/q,q⟩,mem_sigma.mpr ⟨mem_Icc.mpr ⟨ht,(Nat.div_le_self _ _).trans hu⟩,
      (row_iff ht).mpr ⟨hp,?_,he.le.trans hu⟩⟩,he⟩
    exact congrArg (top a b) he
  · intros; rfl

end Core396
#print axioms Core396.peel_sum
end

/- Source: Moments.lean -/
section
open Finset Filter Real
open scoped Topology Classical
noncomputable section
namespace Core396

def nbr (k i : ℕ) := (range (k+1)).erase i
def Y (k i L X n q : ℕ) :=
  ∏ j ∈ nbr k i, bit L X (q*n+(q*k+i-j))
def meanY (k i L X : ℕ) :=
  ((∑ m ∈ Icc 1 X, bit L X m) / (X:ℝ))^(nbr k i).card

theorem Y_binary (k i L X n q : ℕ) : Y k i L X n q = 0 ∨ Y k i L X n q = 1 := by
  simp only [Y,bit,prod_boole]
  split <;> simp

theorem mean_bounds (k i L X : ℕ) : 0 ≤ meanY k i L X ∧ meanY k i L X ≤ 1 := by
  have he : (∑ m ∈ Icc 1 X, bit L X m) ≤ (X:ℝ) := by
    have h : ∀ m ∈ Icc 1 X, bit L X m ≤ (1:ℝ) := fun m _ => by unfold bit; split <;> norm_num
    simpa using sum_le_sum h
  have hp : 0 ≤ ∑ m ∈ Icc 1 X, bit L X m :=
    sum_nonneg (fun m _ => by unfold bit; split <;> norm_num)
  have hh : (∑ m ∈ Icc 1 X, bit L X m)/(X:ℝ) ≤ 1 := by
    rcases Nat.eq_zero_or_pos X with h|h
    · simp [h]
    exact (div_le_iff₀ (by positivity)).mpr (by simpa)
  exact ⟨by unfold meanY; positivity,pow_le_one₀ (by positivity) hh⟩

theorem separated {k i a b q r j l : ℕ} (hi : i ≤ k) (hk : k ≤ a)
    (hq : q ∈ primes a b) (hr : r ∈ primes a b) (hj : j ∈ nbr k i) (hl : l ∈ nbr k i)
    (he : q*(r*k+i-l) = r*(q*k+i-j)) : q = r ∧ j = l := by
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hq
  obtain ⟨h₃,h₄⟩ := mem_filter.mp hr
  have hqk := (mem_Ioc.mp h₁).1
  have hrk := (mem_Ioc.mp h₃).1
  obtain ⟨hji,hj'⟩ := mem_erase.mp hj
  obtain ⟨hli,hl'⟩ := mem_erase.mp hl
  have hjk := mem_range.mp hj'
  have hlk := mem_range.mp hl'
  have hu : j ≤ q*k+i := by have := Nat.le_mul_of_pos_left k h₂.pos; omega
  have hv : l ≤ r*k+i := by have := Nat.le_mul_of_pos_left k h₄.pos; omega
  have h := congrArg (fun x : ℕ => (x:ℤ)) he
  simp only [Nat.cast_mul,Nat.cast_sub hu,Nat.cast_sub hv,Nat.cast_add] at h
  have e : ((i:ℤ)-j)*r = ((i:ℤ)-l)*q := by linarith
  have rq : Rough a q := fun p hp hd => by rwa [(Nat.prime_dvd_prime_iff_eq hp h₂).mp hd]
  have rr : Rough a r := fun p hp hd => by rwa [(Nat.prime_dvd_prime_iff_eq hp h₄).mp hd]
  obtain ⟨eq,ej⟩ := roots rq rr h₂.pos (by omega) (by omega) (by omega) (by omega) e
  exact ⟨eq,by omega⟩

/-- Exact asymptotic monomials, including arbitrary subsets of prime rows.
No convergence of the one-site smooth fraction is required. -/
theorem joint_law {k i a b L : ℕ} (hi : i ≤ k) (hk : k ≤ a) (law : Law L)
    {w : Finset ℕ} (hw : w ⊆ primes a b) (h : ℕ → ℕ) (hh : ∀ X, h X ≤ 2*X) :
    Tendsto (fun X => ((∑ n ∈ Icc 1 (h X), ∏ q ∈ w, Y k i L X n q) -
      ((Icc 1 (h X)).card:ℝ)*(meanY k i L X)^w.card)/(X:ℝ)) atTop (𝓝 0) := by
  have h₀ := law (ℕ × ℕ) (w ×ˢ nbr k i) Prod.fst
    (fun x => x.1*k+i-x.2)
    (fun x hx => (mem_filter.mp (hw (mem_product.mp hx).1)).2.pos)
    (fun x hx y hy hxy he => hxy (Prod.ext
        (separated hi hk (hw (mem_product.mp hx).1) (hw (mem_product.mp hy).1)
          (mem_product.mp hx).2 (mem_product.mp hy).2 he).1
        (separated hi hk (hw (mem_product.mp hx).1) (hw (mem_product.mp hy).1)
          (mem_product.mp hx).2 (mem_product.mp hy).2 he).2))
    (fun _ => 1) h (Eventually.of_forall hh)
  simp only [prod_product, card_product, Nat.mul_comm w.card, pow_mul] at h₀
  exact h₀

end Core396
#print axioms Core396.joint_law
end
end

/- Source: Tilt.lean -/
section
open Finset Filter Real
open scoped Topology Classical
noncomputable section
namespace Core396
/-- A partition function for a finite family of binary choices. -/
theorem partition (w : Finset ℕ) (y : ℕ → ℝ) (z : ℝ) :
    (∏ q ∈ w, (1+(exp z-1)*y q)) =
    ∑ s ∈ w.powerset, (exp z-1)^s.card * ∏ q ∈ s, y q := by
  rw [prod_one_add]
  simp only [prod_mul_distrib,prod_const]

theorem binary_exp (w : Finset ℕ) (y : ℕ → ℝ) (z : ℝ) (hy : ∀ q, y q = 0 ∨ y q = 1) :
    exp (z * ∑ q ∈ w, y q) =
    ∑ s ∈ w.powerset, (exp z-1)^s.card * ∏ q ∈ s, y q := by
  rw [← partition,mul_sum,Real.exp_sum]
  apply prod_congr rfl
  intro q _
  rcases hy q with h|h <;> simp [h]

/-- No requirement that u has a limiting value. -/
theorem bernoulli_bound (w : Finset ℕ) {z u : ℝ} (hz : |z| ≤ 1) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    exp (-(z*u*w.card)) * (∑ s ∈ w.powerset, (exp z-1)^s.card * u^s.card)
      ≤ exp (z^2*w.card) := by
  have h : 1+(exp z-1)*u ≤ exp (z*u+z^2) := by
    have hh := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le hz)).2
    nlinarith [mul_le_mul_of_nonneg_right hh hu, mul_le_mul_of_nonneg_left hu' (sq_nonneg z),
      Real.add_one_le_exp (z*u+z^2)]
  have hp : 0 ≤ 1+(exp z-1)*u := by nlinarith [mul_nonneg (exp_pos z).le hu]
  have e := partition w (fun _ => u) z
  simp only [prod_const] at e
  rw [← e]
  apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp h w.card) (exp_pos _).le)
  rw [← exp_nat_mul,← exp_add]
  apply le_of_eq; congr 1; ring

/-- Derive a centered exponential moment from the given monomial asymptotics. -/
theorem tilt (w : Finset ℕ) (I : ℕ → Finset ℕ) (y : ℕ → ℕ → ℕ → ℝ) (u : ℕ → ℝ)
    (hy : ∀ X n q, y X n q = 0 ∨ y X n q = 1)
    (hu : ∀ X, 0 ≤ u X ∧ u X ≤ 1)
    (hl : ∀ s ∈ w.powerset, Tendsto (fun X : ℕ =>
       ((∑ n ∈ I X, ∏ q ∈ s, y X n q) - (I X).card * (u X)^s.card)/(X:ℝ)) atTop (𝓝 0))
    {z ε : ℝ} (hz : |z| ≤ 1) (he : 0 < ε) :
    ∀ᶠ X in atTop, (∑ n ∈ I X, exp (z * ∑ q ∈ w, (y X n q-u X))) ≤
      (I X).card * exp (z^2*w.card) + ε*X := by
  let err (s : Finset ℕ) (X : ℕ) := (exp z-1)^s.card *
    (((∑ n ∈ I X, ∏ q ∈ s, y X n q) - (I X).card * (u X)^s.card)/(X:ℝ))
  have hh : Tendsto (fun X => ∑ s ∈ w.powerset, err s X) atTop (𝓝 0) := by
    have ht : ∀ s ∈ w.powerset, Tendsto (err s) atTop (𝓝 0) := by
      intro s hs
      simpa only [mul_zero] using (hl s hs).const_mul ((exp z-1)^s.card)
    simpa using tendsto_finsetSum _ ht
  have hε := div_pos he (exp_pos (w.card:ℝ))
  filter_upwards [hh.eventually (gt_mem_nhds hε),eventually_gt_atTop 0] with X hX hx
  let A := exp (-(z*u X*w.card))
  have ha : A ≤ exp (w.card:ℝ) := by
    rw [show A = _ from rfl, Real.exp_le_exp]
    have hp := (hu X).1
    have hb := (hu X).2
    have hr : -(z*u X) ≤ 1 := by nlinarith [(abs_le.mp hz).1]
    simpa [neg_mul] using mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg (α:=ℝ) w.card)
  have hA : 0 ≤ A := (exp_pos _).le
  have point (n : ℕ) : exp (z * ∑ q ∈ w, (y X n q-u X)) =
      A * (∑ s ∈ w.powerset, (exp z-1)^s.card * ∏ q ∈ s, y X n q) := by
    rw [← binary_exp _ _ _ (hy X n),sum_sub_distrib,sum_const,nsmul_eq_mul]
    unfold A; rw [← exp_add]; congr 1; ring
  simp_rw [point]
  rw [← mul_sum,sum_comm]
  let B := ∑ s ∈ w.powerset, (exp z-1)^s.card * (u X)^s.card
  have ident : (∑ s ∈ w.powerset, ∑ n ∈ I X, (exp z-1)^s.card * ∏ q ∈ s, y X n q) =
      (I X).card * B + (∑ s ∈ w.powerset, err s X)*X := by
    unfold B err
    rw [mul_sum,sum_mul,← sum_add_distrib]
    refine sum_congr rfl fun s _ => ?_
    rw [← mul_sum,mul_assoc,div_mul_cancel₀ _ (by positivity : (X:ℝ) ≠ 0)]
    ring
  rw [ident,mul_add]
  apply add_le_add
  · rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left
      (bernoulli_bound w hz (hu X).1 (hu X).2) (by positivity)
  · rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    exact (mul_le_mul_of_nonneg_left hX.le hA).trans
      ((mul_le_mul_of_nonneg_right ha hε.le).trans_eq (mul_div_cancel₀ _ (exp_pos _).ne'))
end Core396
#print axioms Core396.tilt
end
end

/- Source: Adaptive.lean -/
section
open Finset Filter Real
open scoped Topology Classical
noncomputable section
namespace Core396

/-- One-sided control of any data-dependent selection from a fixed finite library.
Take s = 1 for an upper bound and s = -1 for the reverse. Neither the selector
nor the signed scores are assumed independent. -/
theorem adaptive {k i a b L : ℕ} (hi : i ≤ k) (hk : k ≤ a) (law : Law L)
    (W : Finset (Finset ℕ)) (hw : ∀ w ∈ W, w ⊆ primes a b)
    (h : ℕ → ℕ) (hh : ∀ X, h X ≤ 2*X)
    {z s ε : ℝ} (hz : 0 < z) (hs : |z*s| ≤ 1) (he : 0 < ε)
    (u : ℝ) :
    ∀ᶠ X in atTop, ∀ A : ℕ → Finset ℕ, (∀ n ∈ Icc 1 (h X), A n ∈ W) →
    (∑ n ∈ Icc 1 (h X), ∑ q ∈ A n, s*(Y k i L X n q - meanY k i L X)) ≤
      ((Icc 1 (h X)).card:ℝ)*u + exp (-(z*u))/z *
        (W.card * (((Icc 1 (h X)).card:ℝ)*exp ((z*s)^2*(primes a b).card) + ε*X)) := by
  have hall := fun w (hmem : w ∈ W) =>
    tilt w (fun X => Icc 1 (h X)) (Y k i L) (meanY k i L)
      (Y_binary k i L) (mean_bounds k i L)
      (fun _ ht => joint_law hi hk law ((mem_powerset.mp ht).trans (hw w hmem)) h hh) hs he
  filter_upwards [eventually_all_finset W |>.mpr hall] with X hX
  intro A ha
  apply RosetteWords.selection _ W A (fun n q => s*(Y k i L X n q-meanY k i L X)) _ _ _ hz ha
  intro w hm
  simp_rw [← mul_sum, ← mul_assoc z s]
  apply (hX w hm).trans
  gcongr
  exact hw w hm

/-- The selector can inspect every neighbor before choosing its interval,
angles or an empty word. -/
theorem clipped_subset (S : Finset ℕ) (Q d : ℕ) (w : Finset ℕ)
    (hw : w ∈ RosetteWords.clipped S Q d) : w ⊆ S := by
  obtain ⟨⟨v,x,y⟩,hv,rfl⟩ := mem_image.mp hw
  obtain ⟨c,_,hc⟩ := mem_image.mp (mem_product.mp hv).1
  change RosetteWords.joint S _ = v at hc
  subst v
  exact fun _ h => (mem_filter.mp (mem_inter.mp h).1).1

theorem actual_mask {S : Finset ℕ} {Q d t p l r : ℕ}
    (hs : ∀ q ∈ S, 0 < q ∧ q ≤ Q) (hn : S.Nonempty) (hp : 0 < p)
    (hl : l ≤ Q) (hr : r ≤ Q) :
    (S.filter (fun q => ∀ j : Fin d, 2*(q*t % (p^(j.val+2))) < p^(j.val+2))) ∩ Icc l r ∈
      RosetteWords.clipped S Q d := by
  let x := fun j : Fin d => ((t % (p^(j.val+2)):ℕ):ℝ) / ((p^(j.val+2):ℕ):ℝ)
  have hx (j : Fin d) : 0 ≤ x j ∧ x j < 1 := by
    have h : 0 < p^(j.val+2) := pow_pos hp _
    unfold x
    refine ⟨by positivity,(div_lt_one (by positivity)).mpr ?_⟩
    exact_mod_cast Nat.mod_lt t h
  have hh := RosetteWords.clippedMem hs hn x hx hl hr
  convert hh using 2
  ext q
  simp only [RosetteWords.joint,mem_filter,x,RosetteWords.lower_iff _ _ _ (pow_pos hp _),
    Nat.mul_mod_mod]

end Core396
#print axioms Core396.adaptive
#print axioms Core396.actual_mask

namespace Core396
/-- A ring-depth selector can be turned off or clipped anywhere. -/
theorem ring_selector {k i a b L d : ℕ} (hi : i ≤ k) (hk : k ≤ a) (law : Law L)
    (hn : (primes a b).Nonempty) (h : ℕ → ℕ) (hh : ∀ X, h X ≤ 2*X)
    {z s ε : ℝ} (hz : 0 < z) (hs : |z*s| ≤ 1) (he : 0 < ε) (u : ℝ) :
    ∀ᶠ X in atTop, ∀ A : ℕ → Finset ℕ,
      (∀ n ∈ Icc 1 (h X), ∃ p l r : ℕ, 0 < p ∧ l ≤ b ∧ r ≤ b ∧
        A n = ((primes a b).filter (fun q => ∀ j : Fin d,
          2*(q*(n+k) % (p^(j.val+2))) < p^(j.val+2))) ∩ Icc l r) →
    (∑ n ∈ Icc 1 (h X), ∑ q ∈ A n, s*(Y k i L X n q - meanY k i L X)) ≤
      ((Icc 1 (h X)).card:ℝ)*u + exp (-(z*u))/z *
        (((b * (b+1))^d * ((b+1)*(b+1)):ℕ) *
          (((Icc 1 (h X)).card:ℝ)*exp ((z*s)^2*(primes a b).card) + ε*X)) := by
  filter_upwards [adaptive hi hk law _ (clipped_subset (primes a b) b d)
    h hh hz hs he u] with X hx
  intro A hA
  have hh' : ∀ n ∈ Icc 1 (h X), A n ∈ RosetteWords.clipped (primes a b) b d := by
    intro n hn'
    obtain ⟨p,l,r,hp,hl,hr,e⟩ := hA n hn'
    rw [e]
    exact actual_mask (fun q hq => ⟨(mem_filter.mp hq).2.pos,
      (mem_Ioc.mp (mem_filter.mp hq).1).2⟩) hn hp hl hr
  apply (hx A hh').trans
  have hl := RosetteWords.clippedSize (primes a b) b d
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr hl) (by positivity)) (by positivity))
end Core396
#print axioms Core396.ring_selector
end
end

/- Source: Balance.lean -/
section
open Finset
namespace Core396

/-- Exact row comparison. The family of masks may depend on all the scores. -/
theorem balance (J P : Finset ℕ) (M : ℕ → Finset ℕ) (Y α : ℕ → ℝ)
    (c u f : ℝ) (hc : 0 ≤ c) (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hf : 0 ≤ f) (hf' : f ≤ 1) (hb : ∑ p ∈ P, α p ≤ c) :
    f * ((∑ p ∈ P, ∑ q ∈ M p, Y q) - c * ∑ q ∈ J, Y q) ≤
      (∑ p ∈ P, max (∑ q ∈ M p, (Y q - u)) 0) +
      c * max (∑ q ∈ J, (u - Y q)) 0 +
      ∑ p ∈ P, |((M p).card:ℝ) - α p * J.card| := by
  let e := fun p => max (∑ q ∈ M p, (Y q - u)) 0
  let r := fun p => |((M p).card:ℝ) - α p * J.card|
  have h₁ : (∑ p ∈ P, ∑ q ∈ M p, Y q) ≤
      ∑ p ∈ P, (e p + r p + α p * (J.card * u)) := by
    refine sum_le_sum fun p _ => ?_
    have hh : (∑ q ∈ M p, (Y q-u)) ≤ e p := le_max_left _ _
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at hh
    have hr : ((M p).card:ℝ) - α p * J.card ≤ r p := le_abs_self _
    have hh' := (mul_le_mul_of_nonneg_right hr hu).trans
      (mul_le_of_le_one_right (abs_nonneg _) hu')
    linarith
  rw [sum_add_distrib,sum_add_distrib,← sum_mul] at h₁
  have h₂ := mul_le_mul_of_nonneg_right hb (mul_nonneg (Nat.cast_nonneg J.card) hu)
  have h₃ := mul_le_mul_of_nonneg_left (le_max_left (∑ q ∈ J, (u-Y q)) 0) hc
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at h₃
  let H := (∑ p ∈ P, e p) + c * max (∑ q ∈ J, (u-Y q)) 0 + ∑ p ∈ P, r p
  have hH : 0 ≤ H := add_nonneg
    (add_nonneg (sum_nonneg fun _ _ => le_max_right _ _)
      (mul_nonneg hc (le_max_right _ _))) (sum_nonneg fun _ _ => abs_nonneg _)
  refine le_trans (b:=f*H) (mul_le_mul_of_nonneg_left ?_ hf) (mul_le_of_le_one_left hH hf')
  unfold H
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
  linarith
end Core396
#print axioms Core396.balance
end

/- Source: Budget.lean -/
section
open Finset Real
noncomputable section
namespace Core396
def toll (d : ℕ) := (1:ℝ)/2^(d-1)
theorem decreasing {d L : ℕ} (hL : 1 ≤ L) (hd : L ≤ d) :
    ((d:ℝ)+1)*toll d ≤ ((L:ℝ)+1)*toll L := by
  induction d,hd using Nat.le_induction with
  | base => exact le_rfl
  | succ d hd ih =>
    have he : toll (d+1) = toll d / 2 := by
      unfold toll
      rw [div_div,← pow_succ,show d-1+1=d+1-1 by omega]
    have hp : 0 ≤ toll d := by unfold toll; positivity
    rw [he,Nat.cast_add,Nat.cast_one]
    apply le_trans _ ih
    nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) hp]

/-- A single deterministic inequality for all the retained prime rings on one row. -/
theorem ring_budget {L t X : ℕ} (hL : 1 ≤ L) (ht : 0 < t) (htX : t ≤ X) (hX : 1 < X)
    (P : Finset ℕ) (d : ℕ → ℕ) (hp : ∀ p ∈ P, p.Prime ∧ p ∣ t ∧ L ≤ d p ∧ X < p^(d p+1)) :
    ∑ p ∈ P, toll (d p) ≤ (L+1:ℝ) / 2^(L-1) := by
  have hxp : 0 < log (X:ℝ) := log_pos (by exact_mod_cast hX)
  have hprod : ∏ p ∈ P, p ∣ t := by
    have hs : P ⊆ t.primeFactors := fun p h =>
      Nat.mem_primeFactors.mpr ⟨(hp p h).1,(hp p h).2.1,ht.ne'⟩
    exact (prod_dvd_prod_of_subset _ _ id hs).trans (Nat.prod_primeFactors_dvd t)
  have hsum : ∑ p ∈ P, log (p:ℝ) ≤ log (X:ℝ) := by
    rw [← Real.log_prod (fun p h => by exact_mod_cast (hp p h).1.ne_zero)]
    apply Real.log_le_log (prod_pos (fun p h => Nat.cast_pos.mpr (hp p h).1.pos))
    have hh := Nat.cast_le (α:=ℝ) |>.mpr ((Nat.le_of_dvd ht hprod).trans htX)
    simpa only [Nat.cast_prod] using hh
  let c := ((L:ℝ)+1) * toll L
  have hc : 0 ≤ c := by unfold c toll; positivity
  have step (p : ℕ) (h : p ∈ P) : toll (d p) * log X ≤ c * log p := by
    obtain ⟨hpr,_,hl,hx⟩ := hp p h
    have he : log (X:ℝ) ≤ ((d p:ℝ)+1)*log p := by
      have hh : log (X:ℝ) ≤ log ((p:ℝ)^(d p+1)) :=
        Real.log_le_log (by positivity) (by exact_mod_cast hx.le)
      rw [Real.log_pow,Nat.cast_add,Nat.cast_one] at hh
      exact hh
    calc
      _ ≤ toll (d p) * (((d p:ℝ)+1)*log p) :=
        mul_le_mul_of_nonneg_left he (by unfold toll; positivity)
      _ = ((d p:ℝ)+1)*toll (d p)*log p := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (decreasing hL hl) (Real.log_natCast_nonneg _)
  have he := sum_le_sum step
  rw [← sum_mul,← mul_sum] at he
  have hh := (mul_le_mul_iff_left₀ hxp).mp (he.trans (mul_le_mul_of_nonneg_left hsum hc))
  simpa [c,toll,div_eq_mul_inv] using hh
end Core396
#print axioms Core396.ring_budget
end
end

/- Source: Circles.lean -/
section
open Finset RosetteWords
namespace Core396

/-- In the common refinement for two prime rotations, each of the
s coordinates can choose one of exactly #both successful cells. -/
theorem cube_cells {q r : ℕ} (h : Nat.Coprime q r) (hq : q%2=1) (hr : r%2=1)
    (s : ℕ) :
    2^s * Fintype.card (Fin s → ↥(both q r)) = (q*r+1)^s := by
  rw [← pairCells h hq hr, mul_pow]
  simp

theorem power_error {x y : ℝ} (hx : 0 ≤ x) (hy : y ≤ 1) (h : x ≤ y) (s : ℕ) :
    y^s-x^s ≤ s*(y-x) := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hy' := hx.trans h
    have hp := pow_le_one₀ hy' hy (n:=s)
    have h₁ := mul_le_mul_of_nonneg_left ih hx
    have h₂ := mul_le_mul_of_nonneg_right hp (sub_nonneg.mpr h)
    have h₃ := mul_le_of_le_one_left
      (mul_nonneg (Nat.cast_nonneg (α:=ℝ) s) (sub_nonneg.mpr h)) (h.trans hy)
    rw [pow_succ,pow_succ,Nat.cast_succ]
    linarith

theorem pair_covariance {q r : ℕ} (h : Nat.Coprime q r) (hq : q%2=1) (hr : r%2=1)
    (s : ℕ) :
    ((Fintype.card (Fin s → ↥(both q r)) : ℝ) / (2*(q:ℝ)*r)^s) - ((1:ℝ)/2)^s * ((1:ℝ)/2)^s
      ≤ s/(4*(q:ℝ)*r) := by
  have hp : 0 < (q:ℝ) := Nat.cast_pos.mpr (by omega)
  have ht : 0 < (r:ℝ) := Nat.cast_pos.mpr (by omega)
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
  have he : (2:ℝ)^s * (Fintype.card (Fin s → ↥(both q r)) : ℝ) = ((q:ℝ)*r+1)^s := by
    exact_mod_cast cube_cells h hq hr s
  have he' : ((Fintype.card (Fin s → ↥(both q r)) : ℝ) / (2*(q:ℝ)*r)^s) =
      (((q:ℝ)*r+1)/(4*q*r))^s := by
    rw [div_pow,← he,show (4:ℝ)*q*r=2*(2*q*r) by ring, mul_pow (2:ℝ) (2*q*r) s]
    exact (mul_div_mul_left _ _ (by positivity : (2:ℝ)^s ≠ 0)).symm
  rw [he',← mul_pow,show (1:ℝ)/2*(1/2)=1/4 by norm_num]
  have heq : ((q:ℝ)*r+1)/(4*q*r) = 1/4 + 1/(4*q*r) := by field_simp
  have hu : ((q:ℝ)*r+1)/(4*q*r) ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hl : (1:ℝ)/4 ≤ (q*r+1)/(4*q*r) := by rw [heq]; exact le_add_of_nonneg_right (by positivity)
  have hh := power_error (by norm_num : (0:ℝ) ≤ 1/4) hu hl s
  rw [heq] at hh ⊢
  simp only [add_sub_cancel_left,mul_one_div] at hh; exact hh
end Core396
#print axioms Core396.pair_covariance

namespace Core396
/-- Second-moment calculation for any finite equal-cell refinement.
The off-diagonal hypothesis is the cell covariance, in unnormalized form. -/
theorem variance {ι : Type*} (I : Finset ι) (J : Finset ℕ) (m : ι → ℕ → ℝ) (δ : ℝ)
    (hd : 0 ≤ δ) (diag : ∀ t ∈ I, ∀ q ∈ J, m t q ^ 2 ≤ 1)
    (pair : ∀ q ∈ J, ∀ r ∈ J, q ≠ r → (∑ t ∈ I, m t q * m t r) ≤ I.card * δ) :
    (∑ t ∈ I, (∑ q ∈ J, m t q)^2) ≤ I.card * (J.card + (J.card:ℝ)^2*δ) := by
  have step (q : ℕ) (hq : q ∈ J) :
      (∑ r ∈ J, ∑ t ∈ I, m t q * m t r) ≤ I.card + J.card * (I.card * δ) := by
    have h (r : ℕ) (hr : r ∈ J) :
        (∑ t ∈ I, m t q * m t r) ≤ (if r=q then (I.card:ℝ) else 0) + I.card * δ := by
      by_cases he : r=q
      · subst r
        rw [ite_eq_left rfl]
        have hh : (∑ t ∈ I, m t q * m t q) ≤ ∑ _ ∈ I, (1:ℝ) :=
          sum_le_sum (fun t ht => by rw [← sq]; exact diag t ht q hq)
        simp only [sum_const,nsmul_eq_mul,mul_one] at hh
        exact hh.trans (le_add_of_nonneg_right (by positivity))
      · rw [ite_eq_right he,zero_add]
        exact pair q hq r hr (Ne.symm he)
    exact (sum_le_sum h).trans_eq (by simp [sum_add_distrib,hq])
  have e (t : ι) : (∑ q ∈ J, m t q)^2 = ∑ q ∈ J, ∑ r ∈ J, m t q*m t r := by
    rw [sq,sum_mul]; simp_rw [mul_sum]
  simp_rw [e]
  rw [sum_comm]
  calc
    _ ≤ ∑ _ ∈ J, ((I.card:ℝ) + J.card * (I.card * δ)) :=
      sum_le_sum fun q hq => by rw [sum_comm]; exact step q hq
    _ = _ := by rw [sum_const,nsmul_eq_mul]; ring
end Core396
#print axioms Core396.variance
end

/- Source: Small.lean -/
section
open Finset
open scoped Classical
namespace Core396

theorem singleton_gap {n k L X : ℕ} (hk : k < n) (hS : sample k L X = {n})
    (hprod : n.descFactorial (k+1) ∣ n.centralBinom)
    (hsites : ∀ i ≤ k, n-i ∣ (n-i).centralBinom) (b : ℕ) :
    overlap k L X b + ∑ i ∈ range (k+1), losses k L X b i < (sample k L X).card := by
  obtain ⟨h,g⟩ := (ready_iff (max k 2) b n k hk).mpr ⟨hprod,hsites⟩
  have hz : ¬ shortfall (max k 2) b n k := not_not.mpr g
  have he (i : ℕ) (hi : i ∈ range (k+1)) : losses k L X b i = 0 := by
    have hki := Nat.le_of_lt_succ (mem_range.mp hi)
    have hn : ¬ failed (max k 2) b (n-i) := not_not.mpr (h i hki)
    rw [losses_eq k L X b i hki,hS]
    simp [hn]
  rw [sum_eq_zero he,overlap,hS]
  simp [hz]

theorem gap_zero (L b : ℕ) :
    overlap 0 L 1 b + ∑ i ∈ range (0+1), losses 0 L 1 b i < (sample 0 L 1).card := by
  apply singleton_gap (n:=1) (by decide)
  · ext n
    simp only [sample,mem_filter,mem_Icc,mem_singleton]
    constructor
    · intro h; omega
    · rintro rfl; simp; exact fun p hp h => (hp.ne_one h).elim
  · decide
  · intro i h; have : i = 0 := by omega
    subst i; decide

theorem one_sample {L : ℕ} (hl : 0 < L) : sample 1 L (2^L) = {2} := by
  ext n
  simp only [sample,mem_filter,mem_Icc,mem_singleton]
  constructor
  · rintro ⟨⟨h,_⟩,g⟩
    have even (j : ℕ) (hj : j ≤ 1) (h₁ : 1 < n-j) : 2 ∣ n-j := by
      obtain ⟨p,hp⟩ := Nat.nonempty_primeFactors.mpr h₁
      have h₂ := g j hj p hp
      have he : p = 2 := by
        have h₃ := (Nat.prime_of_mem_primeFactors hp).two_le
        by_contra hne
        exact (Nat.pow_lt_pow_left (by omega : 2 < p) hl.ne').not_ge h₂
      rw [← he]; exact Nat.dvd_of_mem_primeFactors hp
    by_contra hne
    have := even 0 (by decide) (by omega)
    have := even 1 (by decide) (by omega)
    omega
  · rintro rfl
    refine ⟨⟨by decide,?_⟩,?_⟩
    · exact Nat.le_self_pow hl.ne' _
    · intro i hi p hp
      have he := Nat.le_of_mem_primeFactors hp
      have hh := (Nat.prime_of_mem_primeFactors hp).two_le
      rw [show p = 2 by omega]

theorem gap_one {L : ℕ} (hl : 0 < L) (b : ℕ) :
    overlap 1 L (2^L) b + ∑ i ∈ range (1+1), losses 1 L (2^L) b i <
      (sample 1 L (2^L)).card := by
  apply singleton_gap (n:=2) (by decide) (one_sample hl) (by decide)
  intro i hi
  have h : i = 0 ∨ i = 1 := by omega
  rcases h with rfl|rfl <;> decide
end Core396
#print axioms Core396.gap_zero
#print axioms Core396.gap_one
end

/- Source: Finish.lean -/
section

open Finset Filter
open scoped Topology Classical
noncomputable section
namespace Core396

/-- Upper bound on the signed excess only. It permits overlaps between losses.
The numerical threshold is NOT assumed here. -/
def Excess : Prop :=
  ∀ k L : ℕ, 2 ≤ L → Law L → ∀ ε : ℝ, 0 < ε →
    ∃ᶠ X : ℕ in atTop,
      (overlap k L X 0 : ℝ) + ∑ i ∈ range (k+1),
        ((losses k L X 0 i : ℝ) - price L * (sample k L X).card) ≤ ε * X

theorem gap_of_excess (h : Excess) : CoreGap := by
  intro k L hl hc law
  obtain ⟨hp,hx⟩ := sample_floor hl law k
  change (k+1:ℝ)*price L < 1 at hc
  let δ := 1-(k+1:ℝ)*price L
  have hd : 0 < δ := sub_pos.mpr hc
  have he : 0 < δ*mass k L/2 := by positivity
  obtain ⟨X,hX,hfloor,hpos⟩ := ((h k L hl law _ he).and_eventually
    (hx.and (eventually_gt_atTop 0))).exists
  refine ⟨X,0,?_⟩
  have hx' : 0 < (X:ℝ) := by positivity
  have hstrict : δ * mass k L / 2 * X < δ * (sample k L X).card := by
    calc
      _ < δ * (mass k L * X) := by nlinarith [mul_pos (mul_pos hd hp) hx']
      _ ≤ _ := mul_le_mul_of_nonneg_left hfloor hd.le
  have hlt := hX.trans_lt hstrict
  rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at hlt
  unfold δ at hlt
  have hh : (overlap k L X 0 : ℝ) + ∑ i ∈ range (k+1), (losses k L X 0 i : ℝ)
      < (sample k L X).card := by linarith
  exact_mod_cast hh

end Core396
#print axioms Core396.sample_floor
#print axioms Core396.gap_of_excess
end
end


/-! ## Blocks -/
section
open Finset Filter
open scoped Classical Topology
noncomputable section
namespace Core396
def digit (p n i : ℕ) := n / p^i % p

lemma decode {p n m a d : ℕ} (_hp : 0 < p)
    (he : n/p^(a+d) = m/p^(a+d)) (hd : ∀ i < d, digit p n (a+i) = digit p m (a+i)) :
    n/p^a = m/p^a := by
  induction d with
  | zero => exact he
  | succ d ih =>
    apply ih _ (fun i hi => hd i (by omega))
    have hx := hd d (by omega)
    unfold digit at hx
    rw [← Nat.add_assoc, pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at he
    have hn := Nat.div_add_mod (n/p^(a+d)) p
    rw [he,hx,Nat.div_add_mod] at hn
    exact hn.symm

def pale (p n a d : ℕ) := ∀ i < d, digit p n (a+1+i) < (p+1)/2

def faded (X p r a d : ℕ) := (Icc 1 X).filter fun n => n%p = r ∧ pale p n a d

theorem faded_card {X p : ℕ} (hp : 0 < p) (r a d : ℕ) :
    #(faded X p r a d) ≤ (X / p^(a+1+d)+1) * (p^a * ((p+1)/2)^d) := by
  let enc := fun n : ℕ => (n/p^(a+1+d), n/p%p^a, fun i : Fin d => digit p n (a+1+i.val))
  let M := (range (X/p^(a+1+d)+1)) ×ˢ (range (p^a) ×ˢ
    (Fintype.piFinset (fun _ : Fin d => range ((p+1)/2))))
  have h : #M = (X / p^(a+1+d)+1) * (p^a * ((p+1)/2)^d) := by
    simp [M,Fintype.card_piFinset]
  rw [← h]
  apply card_le_card_of_injOn enc
  · intro n hn
    obtain ⟨h₁,_,h₂⟩ := mem_filter.mp hn
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
      (mem_Icc.mp h₁).2)),mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ (pow_pos hp _)),
      Fintype.mem_piFinset.mpr (fun i => mem_range.mpr (h₂ i i.isLt))⟩⟩
  · intro n hn m hm e
    simp only [enc,Prod.mk.injEq] at e
    have h := decode (n:=n) (m:=m) (a:=a+1) (d:=d) hp e.1
      (fun i hi => congrFun e.2.2 ⟨i,hi⟩)
    rw [pow_succ',← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul] at h
    have he := Nat.div_add_mod (n/p) (p^a)
    rw [h,e.2.1,Nat.div_add_mod] at he
    have hx := Nat.div_add_mod n p
    rw [← he,(mem_filter.mp hn).2.1,← (mem_filter.mp hm).2.1,Nat.div_add_mod] at hx
    exact hx.symm

lemma digit_hit {p n j : ℕ} (_hp : 0 < p) (h : (p+1)/2 ≤ digit p n j) :
    p^(j+1) ≤ n % p^(j+1) + n % p^(j+1) := by
  have e : n%p^(j+1)/p^j = digit p n j := by rw [pow_succ, Nat.mod_mul_right_div_self]; rfl
  have g := Nat.mul_div_le (n%p^(j+1)) (p^j)
  rw [e] at g
  have h' : p ≤ digit p n j + digit p n j := by omega
  have he := Nat.mul_le_mul_left (p^j) h'
  rw [Nat.mul_add, ← pow_succ] at he
  omega

end Core396

end
end

/-! ## Weak -/
section
open Finset Filter
open scoped Classical Topology
noncomputable section
namespace Core396
def weak (X p r R : ℕ) :=
  (Icc 1 X).filter fun n => n%p = r ∧ n.centralBinom.factorization p < R

theorem block_cover {p X R r d : ℕ} (hp : p.Prime) :
    weak X p r R ⊆ (range R).biUnion (fun i => faded X p r (i*d) d) := by
  intro n hn
  obtain ⟨hn,hr,hv⟩ := mem_filter.mp hn
  by_contra h
  have ex (i : ℕ) (hi : i ∈ range R) : ∃ j < d, (p+1)/2 ≤ digit p n (i*d+1+j) := by
    by_contra! he
    exact h (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hn,hr,he⟩⟩)
  choose! j hj hit using ex
  let B := Nat.log p (n+n) + R*d + 3
  rw [Nat.centralBinom,two_mul,Nat.factorization_choose' hp
    (show Nat.log p (n+n) < B by unfold B; omega)] at hv
  apply hv.not_ge
  refine (card_range R).symm.le.trans (card_le_card_of_injOn (fun i => i*d+1+j i+1) ?_ ?_)
  · intro i hi
    dsimp only
    have hji := hj i hi
    have hm := Nat.mul_le_mul_right d (show i+1 ≤ R from mem_range.mp hi)
    rw [Nat.succ_mul] at hm
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by unfold B; omega⟩,digit_hit hp.pos (hit i hi)⟩
  · intro i hi l hl e
    dsimp only at e
    have := hj i hi
    have := hj l hl
    rcases lt_trichotomy i l with hlt|he|hgt
    · have hh := Nat.mul_le_mul_right d (show i+1 ≤ l from hlt)
      rw [Nat.succ_mul] at hh
      omega
    · exact he
    · have hh := Nat.mul_le_mul_right d (show l+1 ≤ i from hgt)
      rw [Nat.succ_mul] at hh
      omega

lemma faded_bound {X p a d : ℕ} (r : ℕ) (hp : p.Prime) (h : p^(a+1+d) ≤ X) :
    (#(faded X p r a d):ℝ)*p ≤ 2*X*(2/3:ℝ)^d := by
  let T := p^(a+1+d)
  have hT : 0 < T := pow_pos hp.pos _
  have hn : (X/T+1)*T ≤ 2*X := by
    rw [add_mul,one_mul]; have := Nat.div_mul_le_self X T; change T ≤ X at h; omega
  have hnat := hp.two_le
  have hf : (((p+1)/2:ℕ):ℝ) ≤ p * (2/3:ℝ) := by
    have he : (3:ℝ) * (((p+1)/2:ℕ):ℝ) ≤ 2*p := by exact_mod_cast (show 3*((p+1)/2) ≤ 2*p by omega)
    linarith
  have hc := Nat.cast_le (α:=ℝ) |>.mpr (faded_card (X:=X) hp.pos r a d)
  push_cast at hc
  have ht : (((X/T:ℕ):ℝ)+1)*((p:ℝ)^(a+1+d)) ≤ 2*X := by exact_mod_cast hn
  apply (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right ht (show 0 ≤ (2/3:ℝ)^d by positivity))
  change (((X/T:ℕ):ℝ)+1) * ((p:ℝ)^a * _)*p ≤ _
  have he := pow_le_pow_left₀ (by positivity) hf d
  rw [mul_pow] at he
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left he (by positivity)) (by positivity)) (by positivity))
  exact le_of_eq (by ring)

theorem weak_bound {X p R d : ℕ} (r : ℕ) (hp : p.Prime) (h : p^(R*d+1) ≤ X) :
    (#(weak X p r R):ℝ)*p ≤ R*(2*X*(2/3:ℝ)^d) := by
  have hh := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card (block_cover (X:=X) (r:=r) (R:=R)
    (d:=d) hp)).trans card_biUnion_le)
  rw [Nat.cast_sum] at hh
  apply (mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg _)).trans
  rw [sum_mul]
  have ht (i : ℕ) (hi : i ∈ range R) : p^(i*d+1+d) ≤ X := by
    have hm := Nat.mul_le_mul_right d (show i+1 ≤ R from mem_range.mp hi)
    rw [Nat.succ_mul] at hm
    exact (Nat.pow_le_pow_right hp.pos (by omega : i*d+1+d ≤ R*d+1)).trans h
  exact (sum_le_sum (fun i hi => faded_bound r hp (ht i hi))).trans_eq (by simp)

end Core396

end
end

/-! ## Fixed -/
section
open Finset Filter
open scoped Classical Topology
noncomputable section
namespace Core396
def Sparse (S : ℕ → Finset ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ X in atTop, (#(S X):ℝ) ≤ ε*X
lemma sparse_mono {S T : ℕ → Finset ℕ} (hs : Sparse S)
    (ht : ∀ X, T X ⊆ S X) : Sparse T := by
  intro ε he
  filter_upwards [hs ε he] with X hx
  exact (Nat.cast_le.mpr (card_le_card (ht X))).trans hx
lemma sparse_union {S T : ℕ → Finset ℕ} (hs : Sparse S) (ht : Sparse T) :
    Sparse (fun X => S X ∪ T X) := by
  intro ε he
  filter_upwards [hs _ (half_pos he),ht _ (half_pos he)] with X hx hy
  have h := Nat.cast_le (α:=ℝ) |>.mpr (card_union_le (S X) (T X))
  push_cast at h
  linarith
lemma sparse_many (I : Finset ℕ) (f : ℕ → ℕ → Finset ℕ)
    (hs : ∀ i ∈ I, Sparse (f i)) : Sparse (fun X => I.biUnion (fun i => f i X)) := by
  induction I using Finset.induction_on with
  | empty => intro ε he; filter_upwards with X; simp; positivity
  | @insert i I hi ih =>
    simp only [biUnion_insert]
    exact sparse_union (hs i (mem_insert_self _ _)) (ih (fun j hj => hs j (mem_insert_of_mem hj)))

def low (p R X : ℕ) := (Icc 1 X).filter fun n => n.centralBinom.factorization p < R
lemma low_sparse {p : ℕ} (hp : p.Prime) (R : ℕ) : Sparse (low p R) := by
  apply sparse_mono (S := fun X => (range p).biUnion (fun r => weak X p r R))
  · apply sparse_many (range p) (fun r X => weak X p r R)
    intro r _ ε he
    have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 2/3)
      (by norm_num : (2:ℝ)/3 < 1)).const_mul ((R:ℝ)*2)
    rw [mul_zero] at ht
    obtain ⟨d,hd⟩ := (ht.eventually (gt_mem_nhds he)).exists
    filter_upwards [eventually_ge_atTop (p^(R*d+1))] with X hx
    have h := weak_bound r hp hx
    have h₁ : (1:ℝ) ≤ p := by exact_mod_cast hp.pos
    exact (le_mul_of_one_le_right (Nat.cast_nonneg _) h₁).trans
      (h.trans (by linarith [mul_le_mul_of_nonneg_right hd.le (Nat.cast_nonneg (α:=ℝ) X)]))
  · intro X n hn
    obtain ⟨h,g⟩ := mem_filter.mp hn
    exact mem_biUnion.mpr ⟨n%p,mem_range.mpr (Nat.mod_lt _ hp.pos),mem_filter.mpr ⟨h,rfl,g⟩⟩

def divs (u X : ℕ) := (Icc 1 X).filter (fun n => u ∣ n)
lemma divs_le (u X : ℕ) : (#(divs u X):ℝ) ≤ X/(u:ℝ) := by
  apply le_trans _ Nat.cast_div_le
  apply Nat.cast_le.mpr
  suffices #(divs u X) ≤ #(Icc 1 (X/u)) by simpa using this
  apply card_le_card_of_injOn (fun n => n/u)
  · intro n hn
    obtain ⟨h,hd⟩ := mem_filter.mp hn
    obtain ⟨ha,hb⟩ := mem_Icc.mp h
    have hu : 0 < u := Nat.pos_of_dvd_of_pos hd ha
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd ha hd) hu,Nat.div_le_div_right hb⟩
  · intro n hn m hm he
    have hx := congrArg (u*·) he
    simpa only [Nat.mul_div_cancel' (mem_filter.mp hn).2,Nat.mul_div_cancel' (mem_filter.mp hm).2] using hx

def deficit (p k X : ℕ) := (Icc (k+1) X).filter fun n =>
    n.centralBinom.factorization p < (n.descFactorial (k+1)).factorization p

theorem deficit_sparse {p : ℕ} (hp : p.Prime) (k : ℕ) : Sparse (deficit p k) := by
  intro ε he
  have hpp : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  obtain ⟨d,hd⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hpp).eventually_ge_atTop
    (2*(k+1:ℝ)/ε)).exists
  have hp0 : (0:ℝ) < p := by positivity
  have hsmall : 2*(k+1:ℝ) ≤ (p:ℝ)^d*ε := (div_le_iff₀ he).mp hd
  filter_upwards [low_sparse hp ((k+1)*d) _ (half_pos he)] with X hx
  let U := fun i => (divs (p^d) X).image (· + i)
  have hc : deficit p k X ⊆ low p ((k+1)*d) X ∪ (range (k+1)).biUnion U := by
    intro n hn
    obtain ⟨h,hv⟩ := mem_filter.mp hn
    obtain ⟨hl,hu⟩ := mem_Icc.mp h
    by_cases hh : ∃ i ∈ range (k+1), p^d ∣ n-i
    · obtain ⟨i,hi,he⟩ := hh
      have := mem_range.mp hi
      exact mem_union_right _ (mem_biUnion.mpr ⟨i,hi,mem_image.mpr ⟨n-i,
        mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,he⟩,by omega⟩⟩)
    have hpos (i : ℕ) (hi : i ∈ range (k+1)) : n-i ≠ 0 := by
      have := mem_range.mp hi; omega
    rw [Nat.descFactorial_eq_prod_range, Nat.factorization_prod_apply hpos] at hv
    have hb (i : ℕ) (hi : i ∈ range (k+1)) : (n-i).factorization p ≤ d :=
      (lt_of_not_ge (fun g => hh ⟨i,hi,(hp.pow_dvd_iff_le_factorization (hpos i hi)).mpr g⟩)).le
    exact mem_union_left _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hu⟩,
      hv.trans_le ((sum_le_sum hb).trans_eq (by simp))⟩)
  have hU (i : ℕ) (_ : i ∈ range (k+1)) : (#(U i):ℝ) ≤ (X:ℝ)/p^d :=
    (Nat.cast_le.mpr card_image_le).trans (by simpa using divs_le (p^d) X)
  have g := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card hc).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _)))
  rw [Nat.cast_add,Nat.cast_sum] at g
  apply g.trans
  apply (add_le_add hx (sum_le_sum hU)).trans
  rw [sum_const,nsmul_eq_mul,card_range,Nat.cast_add,Nat.cast_one,← mul_div_assoc]
  have hε : ((k:ℝ)+1)*X/p^d ≤ ε/2*X := by
    rw [div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_right hsmall (Nat.cast_nonneg (α:=ℝ) X)]
  linarith
end Core396

end
end

/-! ## Overlap -/
section
open Finset Filter
open scoped Classical Topology
noncomputable section
namespace Core396
theorem overlap_small (k L b : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X in atTop, (overlap k L X b : ℝ) ≤ ε*X := by
  have sp := sparse_many (primes 0 k) (fun p => deficit p k)
    (fun p hp => deficit_sparse (mem_filter.mp hp).2 k)
  filter_upwards [sp ε he] with X hx
  apply le_trans _ hx
  apply Nat.cast_le.mpr
  apply card_le_card
  intro n hn
  obtain ⟨hs,hf⟩ := mem_filter.mp hn
  have hn' := (mem_filter.mp hs).1
  have hpos := (mem_Icc.mp hn').1
  unfold shortfall at hf
  push Not at hf
  obtain ⟨p,hk,hp,hv⟩ := hf
  rw [supply_eq _ _ _ p (by omega) hp] at hv
  exact mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp.pos,hk⟩,hp⟩,mem_filter.mpr ⟨hn',hv⟩⟩

/-- A repeated prime with too few carries. No cutoff on p. -/
def repeats (X : ℕ) := (Icc 1 X).filter fun m => ∃ p : ℕ, p.Prime ∧ p^2 ∣ m ∧
  m.centralBinom.factorization p < m.factorization p

theorem repeat_sparse : Sparse repeats := by
  intro ε he
  let f := fun n : ℕ => (1:ℝ)/(n:ℝ)^2
  obtain ⟨a,ha⟩ := ((tendsto_sum_nat_add f).eventually (gt_mem_nhds (half_pos he))).exists
  have sm : Summable (fun j => f (j+a)) :=
    (summable_nat_add_iff a).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
  let S := fun X => (primes 0 a).biUnion fun p => deficit p 0 X
  have hs : Sparse S := sparse_many (primes 0 a) (fun p => deficit p 0)
    (fun p hp => deficit_sparse (mem_filter.mp hp).2 0)
  filter_upwards [hs _ (half_pos he)] with X hx
  let T := fun j : ℕ => divs ((j+a)^2) X
  have h : repeats X ⊆ S X ∪ (range (X+1)).biUnion T := by
    intro m hm
    obtain ⟨h,p,hp,hd,hv⟩ := mem_filter.mp hm
    by_cases ht : p ≤ a
    · exact mem_union_left _ (mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp.pos,ht⟩,hp⟩,
        mem_filter.mpr ⟨h,by simpa using hv⟩⟩)
    · obtain ⟨hl,hu⟩ := mem_Icc.mp h
      have hh := (Nat.le_of_dvd hl ((dvd_pow_self p (by decide : 2 ≠ 0)).trans hd)).trans hu
      exact mem_union_right _ (mem_biUnion.mpr ⟨p-a,mem_range.mpr (by omega),
        by unfold T; rw [Nat.sub_add_cancel (by omega)]; exact mem_filter.mpr ⟨h,hd⟩⟩)
  have ht := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card h).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _)))
  rw [Nat.cast_add,Nat.cast_sum] at ht
  have hh : ∑ j ∈ range (X+1), (#(T j):ℝ) ≤ ε/2*X := by
    have hh' := sm.sum_le_tsum (range (X+1)) (fun j _ => by unfold f; positivity)
    apply le_trans _ (mul_le_mul_of_nonneg_right (hh'.trans ha.le) (Nat.cast_nonneg (α:=ℝ) X))
    rw [sum_mul]
    apply sum_le_sum
    intro j _
    apply (divs_le _ _).trans
    unfold f
    rw [Nat.cast_pow,one_div,inv_mul_eq_div]
  linarith
#print axioms overlap_small
#print axioms repeat_sparse
end Core396

end
end

/-! ## Weight -/
section
open Finset Filter
open scoped Classical Topology
noncomputable section
namespace Core396
open Real
lemma divs_floor {p X : ℕ} (hp : 0 < p) : X/p ≤ #(divs p X) := by
  rw [show X/p = #(Icc 1 (X/p)) by simp]
  apply card_le_card_of_injOn (p*·)
  · intro j hj
    obtain ⟨h,g⟩ := mem_Icc.mp hj
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hp h,by
      dsimp only; rw [mul_comm]; exact (Nat.le_div_iff_mul_le hp).mp g⟩,dvd_mul_right _ _⟩
  · intro i _ j _ h; exact Nat.eq_of_mul_eq_mul_left hp h

lemma divs_lower {p X : ℕ} (hp : 0 < p) (hx : p ≤ X) :
    (X:ℝ) ≤ 2 * (#(divs p X):ℝ) * p := by
  have h := Nat.lt_mul_div_succ X hp
  rw [Nat.mul_succ] at h
  have he := Nat.mul_le_mul_left p (divs_floor (X:=X) hp)
  have hf := Nat.mul_le_mul_left p (Nat.div_pos hx hp)
  rw [Nat.mul_one] at hf
  exact_mod_cast (show X ≤ 2 * #(divs p X) * p by nlinarith)

lemma log_charge {X : ℕ} (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) :
    ∑ p ∈ P, (#(divs p X):ℝ)*log p ≤ X * log X := by
  have e (p : ℕ) : (#(divs p X):ℝ)*log p =
      ∑ n ∈ Icc 1 X, if p ∣ n then log p else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul]; rfl
  simp_rw [e]
  rw [sum_comm]
  have ht (n : ℕ) (hn : n ∈ Icc 1 X) :
      (∑ p ∈ P, if p ∣ n then log p else 0) ≤ log X := by
    obtain ⟨hl,hu⟩ := mem_Icc.mp hn
    let Q := P.filter (· ∣ n)
    have hh : Q ⊆ n.primeFactors := fun p h => Nat.mem_primeFactors.mpr
      ⟨hp p (mem_filter.mp h).1,(mem_filter.mp h).2,Nat.ne_of_gt hl⟩
    have hb := (Nat.le_of_dvd hl ((prod_dvd_prod_of_subset _ _ id hh).trans
      (Nat.prod_primeFactors_dvd n))).trans hu
    rw [← sum_filter,← log_prod (fun p h => by exact_mod_cast (hp p (mem_filter.mp h).1).ne_zero)]
    apply log_le_log (prod_pos (fun p h => Nat.cast_pos.mpr (hp p (mem_filter.mp h).1).pos))
    simpa only [Nat.cast_prod,Q,id_eq] using (Nat.cast_le (α:=ℝ)).mpr hb
  exact (sum_le_sum ht).trans_eq (by simp)

def deep (D X : ℕ) :=
  ((primes 0 X).filter (fun p => p^D ≤ X)).biUnion fun p => weak X p 0 1

lemma thin_price {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, 4*(2/3:ℝ)^(d-1)*((d:ℝ)+1) ≤ ε := by
  have h := tendsto_pow_const_mul_const_pow_of_lt_one 1
    (by norm_num : (0:ℝ) ≤ 2/3) (by norm_num : (2:ℝ)/3 < 1)
  filter_upwards [h.eventually (gt_mem_nhds (by positivity : 0 < ε/12)),
    eventually_ge_atTop 1] with d hd hd'
  simp only [pow_one] at hd
  rw [show d = d-1+1 by omega,pow_succ] at hd
  rw [show d-1+1=d by omega] at hd
  have hf : (1:ℝ) ≤ d := by exact_mod_cast hd'
  nlinarith [mul_le_mul_of_nonneg_right hf (show 0 ≤ (2/3:ℝ)^(d-1) by positivity)]

theorem deep_bound {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ D in atTop, ∀ X : ℕ, 1 < X → (#(deep D X):ℝ) ≤ ε*X := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (thin_price he)
  filter_upwards [eventually_ge_atTop (N+1)] with D hD X hX
  let P := (primes 0 X).filter (fun p => p^D ≤ X)
  have pr (p : ℕ) (h : p ∈ P) := (mem_filter.mp (mem_filter.mp h).1).2
  have hlog := log_pos (show (1:ℝ) < X by exact_mod_cast hX)
  have hh (p : ℕ) (h : p ∈ P) :
      (#(weak X p 0 1):ℝ)*log X ≤ ε*((#(divs p X):ℝ)*log p) := by
    let d := Nat.log p X
    have hp := pr p h
    have hx := (mem_Ioc.mp (mem_filter.mp (mem_filter.mp h).1).1).2
    have hp0 := Nat.cast_pos (α:=ℝ) |>.mpr hp.pos
    have hd : D ≤ d := Nat.le_log_of_pow_le hp.one_lt (mem_filter.mp h).2
    have hq : p^(1*(d-1)+1) ≤ X := by
      rw [show 1*(d-1)+1=d by omega]
      exact Nat.pow_log_le_self p (by omega)
    have h₁ := weak_bound 0 hp hq
    have h₂ := divs_lower hp.pos hx
    have h₃ : log X ≤ ((d:ℝ)+1)*log p := by
      have h₀ : log X ≤ log ((p:ℝ)^(d+1)) := log_le_log (by positivity)
        (by exact_mod_cast (Nat.lt_pow_succ_log_self hp.one_lt X).le)
      rwa [log_pow,Nat.cast_add,Nat.cast_one] at h₀
    have h₄ := hN d (by omega)
    have h₅ : (#(weak X p 0 1):ℝ) ≤ 4*(2/3:ℝ)^(d-1)*#(divs p X) := by
      rw [← mul_le_mul_iff_left₀ hp0]
      norm_num at h₁
      linarith [mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ (2/3:ℝ)^(d-1))]
    apply (mul_le_mul h₅ h₃ hlog.le (by positivity)).trans
    linarith [mul_le_mul_of_nonneg_right h₄ (mul_nonneg
      (Nat.cast_nonneg (α:=ℝ) #(divs p X)) (log_natCast_nonneg p))]
  have hc : (#(deep D X):ℝ) ≤ ∑ p ∈ P, (#(weak X p 0 1):ℝ) := by
    rw [← Nat.cast_sum]; exact Nat.cast_le.mpr card_biUnion_le
  apply hc.trans
  apply (mul_le_mul_iff_left₀ hlog).mp
  rw [sum_mul,mul_assoc]
  exact (sum_le_sum hh).trans (by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (log_charge P pr) he.le)
#print axioms deep_bound
end Core396

end
end

/-! ## Contrast -/
section
open Finset Filter
open scoped Classical Topology
noncomputable section
namespace Core396
def layer (X m d : ℕ) := m.primeFactors.filter (fun p => Nat.log p X = d)
def blank (m p d : ℕ) := ∀ j : Fin (d-1), 2 * (m % p^(j.val+2)) < p^(j.val+2)
def countBlank (X m d : ℕ) := #((layer X m d).filter fun p => blank m p d)
def charge (X m d : ℕ) : ℝ := ∑ _ ∈ layer X m d, toll d
def contrast (X m d : ℕ) : ℝ := countBlank X m d - charge X m d

lemma charge_total {X m L : ℕ} (D : ℕ) (hL : 1 ≤ L) (hm : 0 < m) (hu : m ≤ X) (hX : 1 < X) :
    ∑ d ∈ Ico L D, charge X m d ≤ price L := by
  let T := m.primeFactors.filter (fun p => Nat.log p X ∈ Ico L D)
  have hb : ∑ p ∈ T, toll (Nat.log p X) ≤ price L := by
    apply ring_budget hL hm hu hX _ (fun p => Nat.log p X)
    intro p hp
    obtain ⟨hg,hr⟩ := mem_filter.mp hp
    obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp hg
    exact ⟨hpr,hd,(mem_Ico.mp hr).1,Nat.lt_pow_succ_log_self hpr.one_lt X⟩
  unfold charge layer
  simp_rw [sum_filter]
  rw [sum_comm]
  unfold T at hb
  rw [sum_filter] at hb
  simpa only [sum_ite_eq] using hb

lemma no_hit {m p : ℕ} (hp : p.Prime) (h : m.centralBinom.factorization p < 1) (d : ℕ) :
    blank m p d := by
  intro j
  by_contra! hn
  rw [Nat.centralBinom,two_mul,Nat.factorization_choose' hp
    (show Nat.log p (m+m) < Nat.log p (m+m)+j.val+3 by omega)] at h
  have hne : 0 < #((Ico 1 (Nat.log p (m+m)+j.val+3)).filter (fun i =>
      p^i ≤ m%p^i + m%p^i)) :=
    card_pos.mpr ⟨j.val+2,mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,by rw [two_mul] at hn; exact hn⟩⟩
  exact h.not_ge hne

lemma miss_cover {X m L D a b : ℕ} (hm : m ∈ Icc 1 X)
    (hs : ∀ p ∈ m.primeFactors, p^L ≤ X) (hf : failed a b m) :
    m ∈ repeats X ∨ m ∈ deep D X ∨ 0 < ∑ d ∈ Ico L D, countBlank X m d := by
  unfold failed at hf
  push Not at hf
  obtain ⟨p,hp,hd,hdef⟩ := hf
  obtain ⟨hl,hu⟩ := mem_Icc.mp hm
  rw [supply_eq _ _ _ _ hl hp] at hdef
  by_cases he : p^2 ∣ m
  · exact .inl (mem_filter.mpr ⟨hm,p,hp,he,hdef⟩)
  have h₀ : m.centralBinom.factorization p < 1 := by
    have h := mt (hp.pow_dvd_iff_le_factorization (by omega : m ≠ 0)).mpr he
    omega
  have hpx := (Nat.le_of_dvd hl hd).trans hu
  have hpm := Nat.mem_primeFactors.mpr ⟨hp,hd,(by omega : m ≠ 0)⟩
  by_cases hh : p^D ≤ X
  · exact .inr (.inl (mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_Ioc.mpr ⟨hp.pos,hpx⟩,hp⟩,hh⟩,mem_filter.mpr ⟨hm,Nat.dvd_iff_mod_eq_zero.mp hd,h₀⟩⟩))
  have hr : Nat.log p X ∈ Ico L D := mem_Ico.mpr
    ⟨Nat.le_log_of_pow_le hp.one_lt (hs p hpm),lt_of_not_ge fun g =>
      hh ((Nat.pow_le_pow_right hp.pos g).trans (Nat.pow_log_le_self _ (by omega)))⟩
  have hc : 0 < countBlank X m (Nat.log p X) :=
    card_pos.mpr ⟨p,mem_filter.mpr ⟨mem_filter.mpr ⟨hpm,rfl⟩,no_hit hp h₀ _⟩⟩
  exact .inr (.inr (hc.trans_le (single_le_sum (f:=countBlank X m) (fun _ _ => Nat.zero_le _) hr)))

end Core396

end
end

/-! ## Bound -/
section
open Finset Filter
open scoped Classical Topology
noncomputable section
namespace Core396
def signed (k L i d X : ℕ) := ∑ n ∈ sample k L X, contrast X (n-i) d

theorem site_bound {k L i X : ℕ} (hi : i ≤ k) (hl : 1 ≤ L) (hx : 1 < X) (D b : ℕ) :
    (losses k L X b i : ℝ) - price L * (sample k L X).card ≤
      (repeats X).card + (deep D X).card + ∑ d ∈ Ico L D, signed k L i d X := by
  let S := sample k L X
  let A := S.filter fun n => failed (max k 2) b (n-i)
  let U := repeats X ∪ deep D X
  have hc : A ⊆ U.image (·+i) ∪ (S.filter fun n => 0 < ∑ d ∈ Ico L D, countBlank X (n-i) d) := by
    intro n hn
    obtain ⟨hn,hf⟩ := mem_filter.mp hn
    obtain ⟨h,hs⟩ := mem_filter.mp hn
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp h
    have hm : n-i ∈ Icc 1 X := mem_Icc.mpr (by omega)
    rcases miss_cover (D:=D) hm (hs i hi) hf with hr|hd|hb
    · exact mem_union_left _ (mem_image.mpr ⟨n-i,mem_union_left _ hr,by omega⟩)
    · exact mem_union_left _ (mem_image.mpr ⟨n-i,mem_union_right _ hd,by omega⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hn,hb⟩)
  have he : A.card ≤ (#(repeats X) + #(deep D X)) +
      ∑ n ∈ S, ∑ d ∈ Ico L D, countBlank X (n-i) d := by
    apply (card_le_card hc).trans
    apply (card_union_le _ _).trans
    apply Nat.add_le_add (card_image_le.trans (card_union_le _ _))
    rw [card_filter]
    exact sum_le_sum fun n _ => by split <;> omega
  have hb (n : ℕ) (hn : n ∈ S) : (∑ d ∈ Ico L D, charge X (n-i) d) ≤ price L := by
    obtain ⟨ha,hb⟩ := mem_Icc.mp (mem_filter.mp hn).1
    exact charge_total D hl (by omega) (by omega) hx
  have hu := sum_le_sum hb
  rw [sum_const,nsmul_eq_mul] at hu
  have he' := (Nat.cast_le (α:=ℝ)).mpr he
  push_cast at he'
  rw [losses_eq k L X b i hi]
  unfold signed contrast
  rw [sum_comm]
  simp_rw [sum_sub_distrib]
  unfold A S at *
  linarith

def LayerControl : Prop :=
  ∀ k L : ℕ, 2 ≤ L → Law L → ∀ i ≤ k, ∀ d ≥ L, ∀ ε : ℝ, 0 < ε →
    ∀ᶠ X in atTop, signed k L i d X ≤ ε*X

theorem finite_error {s : Finset ℕ} {f : ℕ → ℕ → ℝ}
    (h : ∀ i ∈ s, ∀ ε : ℝ, 0 < ε → ∀ᶠ X in atTop, f i X ≤ ε * (X:ℝ)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ X in atTop, ∑ i ∈ s, f i X ≤ ε*(X:ℝ) := by
  induction s using Finset.induction_on with
  | empty => intro ε he; filter_upwards with X; simp; positivity
  | @insert a s ha ih =>
    intro ε he
    filter_upwards [h a (mem_insert_self _ _) _ (half_pos he),
      ih (fun i hi => h i (mem_insert_of_mem hi)) _ (half_pos he)] with X hx hy
    rw [sum_insert ha]; linarith

theorem excess_of_layers (h : LayerControl) : Excess := by
  intro k L hl law ε he
  have one (i : ℕ) (hi : i ∈ range (k+1)) (δ : ℝ) (hd : 0 < δ) :
      ∀ᶠ X in atTop, (losses k L X 0 i:ℝ) - price L * (sample k L X).card ≤ δ*X := by
    have he' : 0 < δ/3 := by positivity
    obtain ⟨D,hD⟩ := (deep_bound he').exists
    have hg := finite_error (s:=Ico L D) (f:=signed k L i)
      (fun d hd => h k L hl law i (mem_range.mp hi |> Nat.le_of_lt_succ) d (mem_Ico.mp hd).1)
    filter_upwards [eventually_gt_atTop 1, repeat_sparse _ he',hg _ he'] with X hx hr hs
    apply (site_bound (Nat.le_of_lt_succ (mem_range.mp hi)) (by omega : 1 ≤ L) hx D 0).trans
    linarith [hD X hx]
  apply Eventually.frequently
  filter_upwards [overlap_small k L 0 (half_pos he),
    finite_error (s:=range (k+1)) (f:=fun i X => (losses k L X 0 i:ℝ) -
      price L * (sample k L X).card) one _ (half_pos he)] with X hx hy
  linarith
#print axioms site_bound
#print axioms excess_of_layers
end Core396

end
end

/-! ## Amp -/
section
open Finset Filter
open scoped Classical Topology
noncomputable section
namespace Core396
def massP (P : Finset ℕ) := ∑ p ∈ P, 1/(p:ℝ)
def degree (P : Finset ℕ) (m : ℕ) : ℝ := ∑ p ∈ P, if p ∣ m then (1:ℝ) else 0
theorem mass_large (a : ℕ) (C : ℝ) : ∃ b ≥ a, C < massP (primes (a^6) (b^6)) := by
  by_contra! h
  let f : ℕ → ℝ := {p : ℕ | Nat.Prime p}.indicator (fun n => 1 / (n:ℝ))
  have hf (n : ℕ) : 0 ≤ f n := by simp [f,Set.indicator]; split <;> positivity
  apply not_summable_one_div_on_primes
  apply summable_of_sum_range_le (c:=(∑ p ∈ range (a^6+1), f p)+C) hf
  intro n
  let b := a+n+1
  have hab : a ≤ b := by unfold b; omega
  have hh := Nat.pow_le_pow_left hab 6
  have hn := Nat.le_self_pow (by decide : 6 ≠ 0) b
  calc
    _ ≤ ∑ p ∈ range (b^6+1), f p :=
      sum_le_sum_of_subset_of_nonneg (range_mono (by unfold b at *; omega)) fun p _ _ => hf p
    _ = (∑ p ∈ range (a^6+1), f p)+massP (primes (a^6) (b^6)) := by
      rw [← sum_range_add_sum_Ico f (show a^6+1 ≤ b^6+1 by omega)]
      unfold massP primes
      rw [sum_filter,show Ico (a^6+1) (b^6+1) = Ioc (a^6) (b^6) by ext; simp]
      simp [f,Set.indicator]; congr 1; ext x; split <;> simp_all
    _ ≤ _ := add_le_add le_rfl (h b hab)

theorem deg_mean {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime) (X : ℕ) :
    massP P * X ≤ (∑ m ∈ Icc 1 X, degree P m) + P.card := by
  unfold degree massP
  rw [sum_comm,sum_mul]
  have hh (p : ℕ) (h : p ∈ P) :
      (1/(p:ℝ))*X ≤ (∑ m ∈ Icc 1 X, if p ∣ m then (1:ℝ) else 0)+1 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,one_div,inv_mul_eq_div,
      div_le_iff₀ (Nat.cast_pos.mpr (hp p h).pos)]
    change (X:ℝ) ≤ ((#(divs p X):ℝ)+1)*p
    have ht := Nat.lt_mul_div_succ X (hp p h).pos
    have hf := Nat.mul_le_mul_left p (Nat.succ_le_succ (divs_floor (X:=X) (hp p h).pos))
    rw [mul_comm]
    exact_mod_cast ht.le.trans hf
  simpa only [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one] using sum_le_sum hh

theorem deg_sq {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime) (X : ℕ) :
    ∑ m ∈ Icc 1 X, (degree P m)^2 ≤ (massP P + (massP P)^2)*X := by
  let e (p m : ℕ) : ℝ := if p ∣ m then 1 else 0
  have he (p : ℕ) : ∑ m ∈ Icc 1 X, e p m ≤ X/(p:ℝ) := by
    unfold e; rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]; exact divs_le _ _
  have h (p : ℕ) (h₁ : p ∈ P) (q : ℕ) (h₂ : q ∈ P) :
      ∑ m ∈ Icc 1 X, e p m * e q m ≤
      (if q=p then 1/(p:ℝ)*X else 0) + 1/(p:ℝ)*(1/(q:ℝ))*X := by
    by_cases hq : p=q
    · subst q
      have hm (m : ℕ) : e p m * e p m = e p m := by unfold e; split <;> simp
      simp only [hm,ite_true]
      exact (he p).trans (by rw [one_div,inv_mul_eq_div]; exact le_add_of_nonneg_right (by positivity))
    have hc := (Nat.coprime_primes (hp p h₁) (hp q h₂)).mpr hq
    have hm (m : ℕ) (_ : m ∈ Icc 1 X) : e p m * e q m ≤ e (p*q) m := by
      unfold e
      by_cases h₃ : p ∣ m
      · by_cases h₄ : q ∣ m
        · simp [h₃,h₄,hc.mul_dvd_of_dvd_of_dvd h₃ h₄]
        · simp [h₄]; split <;> norm_num
      · simp [h₃]; split <;> norm_num
    apply (sum_le_sum hm).trans
    rw [ite_eq_right (Ne.symm hq),zero_add,one_div_mul_one_div,one_div,inv_mul_eq_div,← Nat.cast_mul]
    exact he _
  have heq (m : ℕ) : (degree P m)^2 = ∑ p ∈ P, ∑ q ∈ P, e p m*e q m := by
    unfold degree e; rw [sq,sum_mul]; simp_rw [mul_sum]
  simp_rw [heq]
  rw [sum_comm]
  have h' (p : ℕ) (h₁ : p ∈ P) :
      ∑ m ∈ Icc 1 X, ∑ q ∈ P, e p m * e q m ≤ (1/(p:ℝ) + 1/p*massP P)*X := by
    rw [sum_comm]; apply (sum_le_sum (h p h₁)).trans
    rw [sum_add_distrib,← sum_mul,← mul_sum,sum_ite_eq',ite_eq_left h₁]
    unfold massP; exact le_of_eq (by ring)
  apply (sum_le_sum h').trans
  rw [← sum_mul,sum_add_distrib,← sum_mul]
  unfold massP; exact le_of_eq (by ring)

end Core396

end
end

/-! ## Transfer -/
section
open Finset Filter
open scoped Classical Topology
noncomputable section
namespace Core396
def family (j : ℕ) := primes (j^6) ((j+1)^6)
def weighted (f : ℕ → ℕ → ℝ) (X q : ℕ) := ∑ m ∈ divs q X, f X m
def blockSum (f : ℕ → ℕ → ℝ) (j X : ℕ) := ∑ q ∈ family j, weighted f X q
theorem telescope (f : ℕ → ℕ → ℝ) (X a b : ℕ) (h : a ≤ b) :
    ∑ j ∈ Ico a b, blockSum f j X = ∑ q ∈ primes (a^6) (b^6), weighted f X q := by
  induction b,h using Nat.le_induction with
  | base => simp [primes]
  | succ b hab ih =>
    rw [sum_Ico_succ_top hab,ih]
    unfold blockSum family primes
    simp_rw [sum_filter]
    rw [sum_Ioc_consecutive _ (Nat.pow_le_pow_left hab 6)
      (Nat.pow_le_pow_left (Nat.le_succ _) 6)]

theorem reweight (f : ℕ → ℕ → ℝ) (P : Finset ℕ) (X : ℕ) :
    ∑ q ∈ P, weighted f X q = ∑ m ∈ Icc 1 X, degree P m * f X m := by
  unfold weighted divs degree
  simp_rw [sum_filter,sum_mul,ite_mul,one_mul,zero_mul]
  exact sum_comm

theorem amp_bound (f : ℕ → ℕ → ℝ) {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime)
    (X : ℕ) (hx : 2*P.card ≤ X) (C : ℝ) (hb : ∀ n ∈ Icc 1 X, |f X n| ≤ C)
    {δ : ℝ} (hd : 0 < δ) :
    massP P * (∑ m ∈ Icc 1 X, f X m) ≤ (∑ q ∈ P, weighted f X q)
      + (δ * (2*massP P) + C^2/δ)*X := by
  let M := massP P
  have hm : 0 ≤ M := sum_nonneg (fun i _ => by positivity)
  have hV : ∑ m ∈ Icc 1 X, (M-degree P m)^2 ≤ 2*M*X := by
    simp_rw [sub_sq,sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,
      Nat.card_Icc,Nat.add_sub_cancel,← mul_sum]
    have he : 2*(P.card:ℝ) ≤ X := by exact_mod_cast hx
    unfold M
    linarith [deg_sq hp X, mul_le_mul_of_nonneg_left (deg_mean hp X) hm,
      mul_le_mul_of_nonneg_left he hm]
  have h (m : ℕ) (hn : m ∈ Icc 1 X) : M*f X m ≤ degree P m * f X m +
      (δ * (M-degree P m)^2 + C^2/δ) := by
    have h₁ := sq_le_sq.mpr ((hb m hn).trans (le_abs_self _))
    have h₂ : C^2/δ * δ = C^2 := div_mul_cancel₀ _ hd.ne'
    apply (mul_le_mul_iff_left₀ hd).mp
    nlinarith [sq_nonneg (δ*(M-degree P m)-f X m),sq_nonneg (δ*(M-degree P m))]
  have ht := sum_le_sum h
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,
    Nat.card_Icc,Nat.add_sub_cancel] at ht
  rw [reweight]
  apply ht.trans
  have hg := mul_le_mul_of_nonneg_left hV hd.le
  unfold M at *
  linarith

theorem from_blocks (f : ℕ → ℕ → ℝ) (C : ℝ) (_hC : 0 ≤ C)
    (hb : ∀ X : ℕ, 1 < X → ∀ n ∈ Icc 1 X, |f X n| ≤ C)
    (h : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ j : ℕ in atTop, ∀ᶠ X : ℕ in atTop,
       blockSum f j X ≤ B * (1/(j:ℝ)^2)*X)
    {ε : ℝ} (he : 0 < ε) : ∀ᶠ X in atTop, ∑ m ∈ Icc 1 X, f X m ≤ ε*X := by
  obtain ⟨B,hB,h⟩ := h
  obtain ⟨a,ha⟩ := eventually_atTop.mp h
  let g := fun j : ℕ => 1/(j:ℝ)^2
  let K := B*(∑' j, g j)
  let δ := ε/4
  have hd : 0 < δ := by unfold δ; positivity
  have hK : 0 ≤ K := by unfold K g; positivity
  obtain ⟨b,hab,hM⟩ := mass_large a ((K+C^2/δ)/(ε/2))
  let P := primes (a^6) (b^6)
  have hm : 0 < massP P := lt_of_le_of_lt (by positivity) hM
  have hm' : K+C^2/δ ≤ massP P * (ε/2) := (div_le_iff₀ (by positivity)).mp hM.le
  filter_upwards [eventually_gt_atTop 1,eventually_ge_atTop (2*P.card),
    (eventually_all_finset (Ico a b)).mpr fun j hj => ha j (mem_Ico.mp hj).1] with X hx hx' hf
  have h₁ : (∑ q ∈ P, weighted f X q) ≤ K * X := by
    rw [← telescope f X a b hab]
    apply (sum_le_sum hf).trans
    rw [← sum_mul,← mul_sum]
    have hs : Summable g := Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (hs.sum_le_tsum _ (fun _ _ => by positivity)) hB) (by positivity)
  have h₂ := amp_bound f (P:=P) (fun p hp => (mem_filter.mp hp).2) X hx' C (hb X hx) hd
  apply (mul_le_mul_iff_right₀ hm).mp
  have hd' : 2*δ=ε/2 := by unfold δ; ring
  linarith [mul_le_mul_of_nonneg_right hm' (Nat.cast_nonneg (α:=ℝ) X),
    congrArg (fun z : ℝ => z*massP P*X) hd']
#print axioms from_blocks
end Core396

end
end

/-! ## Score -/
section
open Finset Filter
open scoped Classical Topology
noncomputable section
namespace Core396
theorem layer_card {X n : ℕ} (d : ℕ) (hx : 1 < X) (hn : n ∈ Icc 1 X) :
    #(layer X n d) ≤ d+1 := by
  obtain ⟨hl,hu⟩ := mem_Icc.mp hn
  let S := layer X n d
  have he : (∏ p ∈ S, p) ≤ X := (Nat.le_of_dvd hl
    ((prod_dvd_prod_of_subset _ _ id (show S ⊆ n.primeFactors from filter_subset _ _)).trans
      (Nat.prod_primeFactors_dvd n))).trans hu
  have h (p : ℕ) (hp : p ∈ S) : X ≤ p^(d+1) := by
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hp
    rw [← h₂]
    exact (Nat.lt_pow_succ_log_self (Nat.prime_of_mem_primeFactors h₁).one_lt X).le
  have hb := prod_le_prod h
  rw [prod_const,prod_pow] at hb
  exact le_of_not_gt fun hh => (Nat.pow_lt_pow_right hx hh).not_ge
    (hb.trans (Nat.pow_le_pow_left he _))

def score (k L i d X m : ℕ) := if m+i ∈ sample k L X then contrast X m d else (0:ℝ)
lemma score_bound (k L i d X : ℕ) (hx : 1 < X) (m : ℕ) (hm : m ∈ Icc 1 X) :
    |score k L i d X m| ≤ (d:ℝ)+1 := by
  unfold score
  split
  · have hc : (#(layer X m d):ℝ) ≤ (d:ℝ)+1 := by exact_mod_cast layer_card d hx hm
    have he : (countBlank X m d:ℝ) ≤ #(layer X m d) := Nat.cast_le.mpr
      (card_filter_le _ _)
    have ht : toll d ≤ 1 := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1)
      (one_le_pow₀ (by norm_num : (1:ℝ)≤2)) |>.trans (by norm_num)
    have hf : charge X m d ≤ #(layer X m d) := by
      unfold charge; rw [sum_const,nsmul_eq_mul]
      exact mul_le_of_le_one_right (by positivity) ht
    have hg : 0 ≤ charge X m d := sum_nonneg fun _ _ => by unfold toll; positivity
    unfold contrast; rw [abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) (countBlank X m d)]
  · rw [abs_zero]; positivity

lemma signed_sum {k i : ℕ} (hi : i ≤ k) (L d X : ℕ) :
    signed k L i d X = ∑ m ∈ Icc 1 X, score k L i d X m := by
  unfold score signed
  rw [← sum_filter]
  apply sum_bij' (fun n _ => n-i) (fun m _ => m+i)
  · intro n hn
    obtain ⟨hl,hu⟩ := mem_Icc.mp (mem_filter.mp hn).1
    exact mem_filter.mpr ⟨mem_Icc.mpr (by omega),by rwa [Nat.sub_add_cancel (by omega : i ≤ n)]⟩
  · exact fun _ h => (mem_filter.mp h).2
  · intro n hn; have := (mem_Icc.mp (mem_filter.mp hn).1).1; omega
  · intros; omega
  · intros; rfl

lemma weighted_sum (f : ℕ → ℕ → ℝ) (X q : ℕ) (hp : 0 < q) :
    weighted f X q = ∑ t ∈ Icc 1 (X/q), f X (q*t) := by
  symm
  apply sum_bij' (fun t _ => q*t) (fun m _ => m/q)
  · intro n hn
    obtain ⟨h,g⟩ := mem_Icc.mp hn
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hp h,by
      rw [mul_comm]; exact (Nat.le_div_iff_mul_le hp).mp g⟩,dvd_mul_right _ _⟩
  · intro m hm
    obtain ⟨h,g⟩ := mem_filter.mp hm
    obtain ⟨hl,hu⟩ := mem_Icc.mp h
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hl g) hp,Nat.div_le_div_right hu⟩
  · intro t _; exact Nat.mul_div_cancel_left t hp
  · intro m hm; exact Nat.mul_div_cancel' (mem_filter.mp hm).2
  · intros; rfl

def len (k j X : ℕ) := X/(j+1)^6 - (k+1)

theorem width6 {j : ℕ} (hj : 1 ≤ j) : (j+1)^6 ≤ j^6 + 63*j^5 := by
  have h (r : ℕ) (hr : r ≤ 5) := Nat.pow_le_pow_right hj hr
  linarith [h 0 (by decide),h 1 (by decide),h 2 (by decide),h 3 (by decide),h 4 (by decide)]

theorem family_card {j : ℕ} (hj : 1 ≤ j) : #(family j) ≤ 63*j^5 := by
  apply (card_filter_le _ _).trans
  rw [Nat.card_Ioc]
  have := width6 hj
  omega

end Core396

end
end

/-! ## Trim -/
section
open Finset Filter
open scoped Classical Topology
noncomputable section
namespace Core396
lemma range_cost {j k X q : ℕ} (hj : 1 ≤ j) (hq : q ∈ family j)
    (hx : (k+2)*j^7 ≤ X) :
    (((X/q - len k j X:ℕ):ℝ)) ≤ 64 * X / (j:ℝ)^7 := by
  obtain ⟨hl,hu⟩ := mem_Ioc.mp (mem_filter.mp hq).1
  let U := (j+1)^6
  have hu0 : 0 < U := by unfold U; positivity
  have h₁ : (X/q)*j^6 ≤ X := (Nat.mul_le_mul_left _ hl.le).trans (Nat.div_mul_le_self _ _)
  have h₂ := Nat.lt_mul_div_succ X hu0
  have h₃ : X/U+1 ≤ len k j X + (k+2) := by unfold len U; omega
  have h₄ : (X/q)*j^7 ≤ X*j := by rw [show j^7=j^6*j by ring,← mul_assoc]; exact Nat.mul_le_mul_right j h₁
  have h₅ : U*j ≤ j^7 + 63*U := by
    have h₀ : j^6 ≤ U := hl.le.trans hu
    have hh : U ≤ j^6+63*j^5 := width6 hj
    linarith [Nat.mul_le_mul_right j hh]
  have h₇ : X*j ≤ (X/U+1)*j^7 + 63*X := by
    have h₈ : X*(U*j) ≤ X*(j^7 + 63*U) := Nat.mul_le_mul_left X h₅
    apply Nat.le_of_mul_le_mul_left _ hu0
    linarith [Nat.mul_le_mul_right (j^7) h₂.le]
  have h₉ : (X/q - len k j X)*j^7 ≤ 64*X := by
    rw [Nat.sub_mul]
    have hh := Nat.mul_le_mul_right (j^7) h₃
    rw [add_mul (len k j X)] at hh
    omega
  rw [le_div_iff₀ (by positivity)]
  exact_mod_cast h₉

lemma fits {q j k X t : ℕ} (hq : q ∈ family j)
    (ht : t ∈ Icc 1 (len k j X)) : q*(t+k)+q ≤ X := by
  have h := (mem_Icc.mp ht)
  have hh : t+k+1 ≤ X/(j+1)^6 := by unfold len at h; omega
  have hq' := (mem_Ioc.mp (mem_filter.mp hq).1).2
  rw [← Nat.mul_succ,mul_comm]
  exact (Nat.mul_le_mul_left _ hq').trans ((Nat.le_div_iff_mul_le (by positivity)).mp hh)

def rect (f : ℕ → ℕ → ℝ) (k j X : ℕ) :=
  ∑ t ∈ Icc 1 (len k j X), ∑ q ∈ family j, f X (q*(t+k))

theorem trim {j X k : ℕ} (hj : 1 ≤ j) (hx : (k+2)*j^7 ≤ X)
    (f : ℕ → ℕ → ℝ) (C : ℝ) (hc : 0 ≤ C) (hb : ∀ m ∈ Icc 1 X, |f X m| ≤ C) :
    blockSum f j X ≤ rect f k j X + (4032*C)*(1/(j:ℝ)^2)*X := by
  have h₁ (q : ℕ) (hq : q ∈ family j) : weighted f X q ≤
      (∑ t ∈ Icc 1 (len k j X), f X (q*(t+k))) + 64*X/(j:ℝ)^7*C := by
    let S := (Icc 1 (len k j X)).image (· + k)
    have hp := (mem_filter.mp hq).2.pos
    have hs : S ⊆ Icc 1 (X/q) := by
      intro n hn
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hn
      have := (mem_Icc.mp ht).1
      apply mem_Icc.mpr; refine ⟨by omega,?_⟩
      rw [Nat.le_div_iff_mul_le hp,mul_comm]
      have := fits hq ht; omega
    have he : ∑ t ∈ S, f X (q*t) = ∑ t ∈ Icc 1 (len k j X), f X (q*(t+k)) :=
      sum_image (f:=fun t => f X (q*t)) (fun a _ b _ h => Nat.add_right_cancel h)
    rw [weighted_sum _ _ _ hp,← he,← sub_le_iff_le_add',← sum_sdiff_eq_sub hs]
    apply (sum_le_card_nsmul _ _ C ?_).trans
    · rw [nsmul_eq_mul,card_sdiff_of_subset hs,show #S = len k j X by
        unfold S; rw [card_image_of_injective _ (fun _ _ h => Nat.add_right_cancel h)]; simp,
        Nat.card_Icc,Nat.add_sub_cancel]
      exact mul_le_mul_of_nonneg_right (range_cost hj hq hx) hc
    · intro t ht
      obtain ⟨h₀,h₁⟩ := mem_Icc.mp (mem_sdiff.mp ht).1
      apply (le_abs_self _).trans
      apply hb
      exact mem_Icc.mpr ⟨Nat.mul_pos hp h₀,by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hp).mp h₁⟩
  unfold blockSum rect
  apply (sum_le_sum h₁).trans
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,sum_comm]
  apply add_le_add le_rfl
  have hn : (#(family j):ℝ) ≤ 63*j^5 := by exact_mod_cast family_card hj
  apply (mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ 64*X/(j:ℝ)^7*C)).trans
  exact le_of_eq (by field_simp; ring)

end Core396

end
end

/-! ## Penalty -/
section
open Finset Filter
open scoped Classical Topology
noncomputable section
namespace Core396
open Real
def sizeBound (j r : ℕ) := (((j+1)^6)*((j+1)^6+1))^r * (((j+1)^6+1)*((j+1)^6+1))
theorem size_decay (r : ℕ) :
    ∀ᶠ j : ℕ in atTop, (sizeBound j r:ℝ)*exp (-(j:ℝ)^3) ≤ 1 := by
  let h := (r+1)*2
  have ht := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero (6*h)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul (65^h)
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one),eventually_ge_atTop 1] with j hj h₁
  have h₂ : (j+1)^6+1 ≤ 65*j^6 := by
    have h₃ := Nat.pow_le_pow_left (show j+1 ≤ 2*j by omega) 6
    rw [mul_pow] at h₃
    have h₄ : 1 ≤ j^6 := Nat.one_le_pow _ _ h₁
    linarith
  have hs : sizeBound j r ≤ (65*j^6)^h := by
    unfold sizeBound h
    rw [Nat.mul_comm (r+1),pow_mul,pow_succ _ r, sq]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.mul_le_mul (by omega) h₂) _) (Nat.mul_le_mul h₂ h₂)
  have he : exp (-(j:ℝ)^3) ≤ exp (-j) := by
    rw [exp_le_exp, neg_le_neg_iff]; exact_mod_cast Nat.le_self_pow (by decide : 3 ≠ 0) j
  apply (mul_le_mul (Nat.cast_le (α:=ℝ) |>.mpr hs) he (exp_pos _).le (by positivity)).trans
  push_cast
  rw [mul_pow,← pow_mul,mul_assoc]
  exact hj.le

theorem len_bound (k j X : ℕ) : (len k j X : ℝ)*j^6 ≤ X := by
  have ht : len k j X * j^6 ≤ X := (Nat.mul_le_mul
    (Nat.sub_le _ _) (Nat.pow_le_pow_left (Nat.le_succ j) 6)).trans (Nat.div_mul_le_self X _)
  exact_mod_cast ht

theorem penalty {r j X k : ℕ} (hj : 1 ≤ j)
    (hs : (sizeBound j r:ℝ)*exp (-(j:ℝ)^3) ≤ 1) {s : ℝ} (hs' : s^2=1) :
    ((Icc 1 (len k j X)).card:ℝ)*(64*j^4) + exp (-((1/(j:ℝ))*(64*j^4)))/(1/(j:ℝ)) *
      ((sizeBound j r:ℝ)*(((Icc 1 (len k j X)).card:ℝ)*exp (((1/(j:ℝ))*s)^2*(family j).card) +
      (1/(j:ℝ)^6)*X)) ≤ 66*(1/(j:ℝ)^2)*X := by
  rw [Nat.card_Icc,Nat.add_sub_cancel]
  have hp : 0 < (j:ℝ) := by positivity
  have h₁ : (1:ℝ) ≤ j := by exact_mod_cast hj
  have h₂ : ((1/(j:ℝ))*s)^2*(family j).card ≤ 63*(j:ℝ)^3 := by
    rw [mul_pow,hs',mul_one,one_div,inv_pow,inv_mul_eq_div,div_le_iff₀ (by positivity)]
    have hh : (#(family j):ℝ) ≤ 63*j^5 := by exact_mod_cast family_card hj
    linarith
  have h₃ : (1/(j:ℝ))*(64*j^4) = 64*j^3 := by field_simp
  have h₄ : (len k j X:ℝ) ≤ 1/(j:ℝ)^6*X := by
    rw [one_div,inv_mul_eq_div,le_div_iff₀ (by positivity)]; exact len_bound _ _ _
  let E := exp (63*(j:ℝ)^3)
  have he : (1:ℝ) ≤ E := Real.one_le_exp_iff.mpr (by positivity)
  have hmain := mul_le_mul h₄ (exp_le_exp.mpr h₂) (exp_pos _).le (by positivity)
  rw [h₃]
  apply le_trans (add_le_add (mul_le_mul_of_nonneg_right h₄ (by positivity))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (add_le_add hmain (le_mul_of_one_le_right (show 0 ≤ 1/(j:ℝ)^6*X by positivity) he))
      (Nat.cast_nonneg _)) (by positivity)))
  have hp' : exp (-(64*(j:ℝ)^3))*E=exp (-(j:ℝ)^3) := by unfold E; rw [← exp_add]; congr 1; ring
  rw [← hp'] at hs
  change _ + _ * (_ * (_ * E + _ * E)) ≤ _
  field_simp
  rw [mul_comm (64:ℝ) _] at hs
  have h₅ := one_le_pow₀ (n:=3) h₁
  linarith [mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α:=ℝ) X),
    mul_le_mul_of_nonneg_right h₅ (Nat.cast_nonneg (α:=ℝ) X)]
end Core396

end
end

/-! ## Select -/
section
open Finset Filter
open scoped Classical Topology
noncomputable section
namespace Core396
def misses (j t p r : ℕ) := (family j).filter fun q => ∀ a : Fin r,
    2*(q*t % p^(a.val+2)) < p^(a.val+2)
def testSets (j t r X : ℕ) := insert (∅ : Finset ℕ) ((Icc 1 X).image fun p => misses j t p r)
def tiltScore (k i L X n : ℕ) (s : ℝ) (w : Finset ℕ) :=
    ∑ q ∈ w, s*(Y k i L X n q - meanY k i L X)
def best (k i L X n j r : ℕ) (s : ℝ) := (testSets j (n+k) r X).sup'
  (by unfold testSets; exact insert_nonempty _ _) (tiltScore k i L X n s)

lemma best_ge {k i L X n j r p : ℕ} {s : ℝ} (hp : p ∈ Icc 1 X) :
    max (tiltScore k i L X n s (misses j (n+k) p r)) 0 ≤ best k i L X n j r s := by
  unfold best
  apply max_le
  · apply le_sup'
    exact mem_insert_of_mem (mem_image.mpr ⟨p,hp,rfl⟩)
  · have h : tiltScore k i L X n s ∅ = 0 := by simp [tiltScore]
    rw [← h]
    apply le_sup'
    exact mem_insert_self _ _
theorem selection_bound {k i L : ℕ} (hi : i ≤ k) (law : Law L) (r : ℕ)
    {s : ℝ} (hs : s = 1 ∨ s = -1) :
    ∀ᶠ j : ℕ in atTop, ∀ᶠ X : ℕ in atTop, (∑ n ∈ Icc 1 (len k j X), best k i L X n j r s)
      ≤ 66*(1/(j:ℝ)^2)*X := by
  filter_upwards [size_decay r,eventually_ge_atTop (k+1)] with j hsize hj
  have hj' : 1 ≤ j := by omega
  have hk : k ≤ j^6 := (show k ≤ j by omega).trans (Nat.le_self_pow (by decide) _)
  have hpos : 0 < 1/(j:ℝ) := by positivity
  have hs' : |1/(j:ℝ)*s| ≤ 1 := by
    have he : (1:ℝ) ≤ j := by exact_mod_cast hj'
    rcases hs with rfl|rfl <;> simp only [mul_one,mul_neg,abs_neg,abs_of_pos hpos] <;> exact (div_le_iff₀ (by positivity)).mpr (by simpa)
  have H (X) : len k j X ≤ 2*X := (Nat.sub_le _ _).trans
    ((Nat.div_le_self _ _).trans (by omega))
  by_cases hn : (family j).Nonempty
  · filter_upwards [ring_selector (d:=r) hi hk law hn _ H hpos hs'
      (by positivity : 0 < 1/(j:ℝ)^6) (64*(j:ℝ)^4)] with X hX
    have ex (n : ℕ) : ∃ w ∈ testSets j (n+k) r X, best k i L X n j r s = tiltScore k i L X n s w :=
      exists_mem_eq_sup' (s:=testSets j (n+k) r X) (insert_nonempty _ _) (tiltScore k i L X n s)
    choose A hA e using ex
    have hm (n : ℕ) (_ : n ∈ Icc 1 (len k j X)) :
        ∃ p l b : ℕ, 0 < p ∧ l ≤ (j+1)^6 ∧ b ≤ (j+1)^6 ∧
          A n = misses j (n+k) p r ∩ Icc l b := by
      rcases mem_insert.mp (hA n) with h|h
      · exact ⟨1,1,0,by decide,by exact Nat.one_le_pow _ _ (by omega),by omega,by simp [h]⟩
      obtain ⟨p,hp,he⟩ := mem_image.mp h
      refine ⟨p,0,(j+1)^6,(mem_Icc.mp hp).1,Nat.zero_le _,le_rfl,?_⟩
      rw [← he]
      symm
      apply inter_eq_left.mpr
      intro q hq
      exact mem_Icc.mpr ⟨Nat.zero_le _,(mem_Ioc.mp (mem_filter.mp (mem_filter.mp hq).1).1).2⟩
    simp_rw [e]
    exact (hX A hm).trans (penalty hj' hsize (by rcases hs with rfl|rfl <;> norm_num))
  · have hz := not_nonempty_iff_eq_empty.mp hn
    filter_upwards with X
    have hb (n : ℕ) : best k i L X n j r s ≤ 0 := by
      apply sup'_le
      intro w hw
      rcases mem_insert.mp hw with h|h
      · simp [h,tiltScore]
      obtain ⟨p,_,rfl⟩ := mem_image.mp h
      simp [misses,hz,tiltScore]
    exact (sum_nonpos fun n _ => hb n).trans (by positivity)
#print axioms selection_bound
end Core396

end
end

/-! ## Factor -/
section
open Finset Filter
open scoped Classical Topology
noncomputable section
namespace Core396
theorem eqlayer {q X d t : ℕ} (hp : q.Prime) (h : q^(d+1) ≤ X) (ht : 0 < t) :
    layer X (q*t) d = layer X t d := by
  have hh : d+1 ≤ Nat.log q X := Nat.le_log_of_pow_le hp.one_lt h
  unfold layer
  rw [Nat.primeFactors_mul hp.ne_zero ht.ne',hp.primeFactors]
  ext p
  simp only [mem_filter,mem_union,mem_singleton]
  by_cases he : p=q
  · subst p; omega
  · simp [he]

lemma ind_pair (A B : Prop) [Decidable A] [Decidable B] [Decidable (A ∧ B)] :
    (if A ∧ B then (1:ℝ) else 0) = (if A then (1:ℝ) else 0) * (if B then (1:ℝ) else 0) := by
  by_cases h : A <;> simp [h]

theorem sample_prod {q k i X t L : ℕ} (hp : q.Prime) (h : q^L ≤ X)
    (hi : i ≤ k) (ht : 1 ≤ t) (hx : q*(t+k)+i ≤ X) :
    (if q*(t+k)+i ∈ sample k L X then (1:ℝ) else 0) = bit L X (t+k)*Y k i L X t q := by
  have hh : t+k ≤ q*(t+k) := Nat.le_mul_of_pos_left _ hp.pos
  have htk : 0 < t+k := by omega
  have mid : (∀ p ∈ (q*(t+k)).primeFactors, p^L ≤ X) ↔
      ∀ p ∈ (t+k).primeFactors, p^L ≤ X := by
    rw [Nat.primeFactors_mul hp.ne_zero htk.ne',hp.primeFactors]
    simp [h]
  have hiff : q*(t+k)+i ∈ sample k L X ↔
      (0 < t+k ∧ ∀ p ∈ (t+k).primeFactors, p^L ≤ X) ∧
       ∀ r ∈ nbr k i, 0 < q*t+(q*k+i-r) ∧ ∀ p ∈ (q*t+(q*k+i-r)).primeFactors, p^L ≤ X := by
    have eq (r : ℕ) (hr : r ≤ k) : q*(t+k)+i-r = q*t+(q*k+i-r) := by
      rw [Nat.mul_add]; have := Nat.le_mul_of_pos_left k hp.pos; omega
    constructor
    · intro hn
      have hw := (mem_filter.mp hn).2
      refine ⟨⟨htk,mid.mp (by simpa using hw i hi)⟩,?_⟩
      intro r hr
      have he := Nat.le_of_lt_succ (mem_range.mp (mem_erase.mp hr).2)
      rw [← eq r he]
      exact ⟨by omega,hw r he⟩
    · rintro ⟨⟨_,hc⟩,hg⟩
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hx⟩,?_⟩
      intro r hr
      by_cases he : r=i
      · subst r; rw [Nat.add_sub_cancel]; exact mid.mpr hc
      rw [eq r hr]
      exact (hg r (mem_erase.mpr ⟨he,mem_range.mpr (by omega)⟩)).2
  rw [Y]
  simp only [bit,prod_boole]
  simp only [hiff]
  apply ind_pair

def residual (j X t d : ℕ) : ℝ :=
  ∑ p ∈ layer X t d, |(#(misses j t p (d-1)):ℝ) - toll d * (family j).card|

theorem factor_row {k i L d X j n : ℕ} (hi : i ≤ k) (hl : L ≤ d) (hj : k+1 ≤ j)
    (hX : ((j+1)^6)^(d+1) ≤ X) (hn : n ∈ Icc 1 (len k j X)) :
    (∑ q ∈ family j, score k L i d X (q*(n+k))) =
     bit L X (n+k) * ((∑ p ∈ layer X (n+k) d, ∑ q ∈ misses j (n+k) p (d-1), Y k i L X n q) -
       charge X (n+k) d * ∑ q ∈ family j, Y k i L X n q) := by
  let P := layer X (n+k) d
  have pos := (mem_Icc.mp hn).1
  have eq (q : ℕ) (hq : q ∈ family j) :
      score k L i d X (q*(n+k)) = bit L X (n+k) *
        ((∑ p ∈ P, if blank (q*(n+k)) p d then Y k i L X n q else 0) -
          charge X (n+k) d * Y k i L X n q) := by
    have hp := (mem_filter.mp hq).2
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp (mem_filter.mp hq).1
    have hs := (Nat.pow_le_pow_left h₂ _).trans hX
    have hx := fits hq hn
    have h₃ := Nat.le_self_pow (by decide : 6 ≠ 0) j
    have hw := sample_prod hp ((Nat.pow_le_pow_right hp.pos (by omega : L ≤ d+1)).trans hs)
      hi pos (by omega)
    have hc : charge X (q*(n+k)) d = charge X (n+k) d := by
      unfold charge; rw [eqlayer hp hs (by omega)]
    have he : (countBlank X (q*(n+k)) d:ℝ) * Y k i L X n q =
        ∑ p ∈ P, if blank (q*(n+k)) p d then Y k i L X n q else 0 := by
      unfold countBlank
      rw [eqlayer hp hs (by omega),← sum_filter,sum_const,nsmul_eq_mul]
    rw [← he,← sub_mul,mul_left_comm,← hw,score,contrast,hc]
    split <;> simp
  rw [sum_congr rfl eq,← mul_sum,sum_sub_distrib,← mul_sum,sum_comm]
  simp only [misses,sum_filter,blank,P]
  congr! 10
  congr 1

end Core396

end
end

/-! ## Row -/
section
open Finset Filter
open scoped Classical Topology
noncomputable section
namespace Core396

lemma best_nonneg (k i L X n j r : ℕ) (s : ℝ) : 0 ≤ best k i L X n j r s := by
  have h : tiltScore k i L X n s ∅ = 0 := by simp [tiltScore]
  rw [← h]
  apply le_sup'
  exact mem_insert_self _ _

theorem row_bound {k i L d X j n : ℕ} (hi : i ≤ k) (hl : L ≤ d) (hj : k+1 ≤ j)
    (hx : 1 < X) (hX : ((j+1)^6)^(d+1) ≤ X) (hn : n ∈ Icc 1 (len k j X)) :
    (∑ q ∈ family j, score k L i d X (q*(n+k))) ≤
      (d+1:ℝ)*best k i L X n j (d-1) 1 + (d+1:ℝ)*best k i L X n j 0 (-1)
       + residual j X (n+k) d := by
  rw [factor_row hi hl hj hX hn]
  have he : n+k ∈ Icc 1 X := by
    obtain ⟨ha,hb⟩ := mem_Icc.mp hn
    unfold len at hb
    have := Nat.div_le_self X ((j+1)^6)
    exact mem_Icc.mpr (by omega)
  have hc : (#(layer X (n+k) d):ℝ) ≤ d+1 := by exact_mod_cast layer_card d hx he
  have hf : 0 ≤ bit L X (n+k) ∧ bit L X (n+k) ≤ 1 := by unfold bit; split <;> norm_num
  obtain ⟨hu,hu'⟩ := mean_bounds k i L X
  have hh : 0 ≤ charge X (n+k) d := sum_nonneg fun _ _ => by unfold toll; positivity
  have hz : charge X (n+k) d ≤ d+1 := by
    unfold charge
    rw [sum_const,nsmul_eq_mul]
    apply le_trans _ hc
    exact mul_le_of_le_one_right (by positivity)
      ((one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1)
        (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))).trans (by norm_num))
  have h := balance (family j) (layer X (n+k) d) (fun p => misses j (n+k) p (d-1))
    (Y k i L X n) (fun _ => toll d) _ _ _ hh hu hu' hf.1 hf.2 le_rfl
  apply h.trans
  refine add_le_add (add_le_add ?_ ?_) le_rfl
  · apply le_trans _ (mul_le_mul_of_nonneg_right hc (best_nonneg _ _ _ _ _ _ _ _))
    rw [← nsmul_eq_mul]
    apply sum_le_card_nsmul
    intro p hp
    have hm := (mem_filter.mp hp).1
    have hg : p ∈ Icc 1 X := mem_Icc.mpr ⟨Nat.pos_of_mem_primeFactors hm,
        (Nat.le_of_mem_primeFactors hm).trans (mem_Icc.mp he).2⟩
    simpa only [tiltScore,one_mul] using (best_ge (k:=k) (i:=i) (L:=L) (j:=j)
      (r:=d-1) (n:=n) (s:=1) hg)
  · apply mul_le_mul hz _ (le_max_right _ _) (by positivity)
    have h0 : misses j (n+k) 1 0 = family j := by ext; simp [misses]
    have h₁ := best_ge (k:=k) (i:=i) (L:=L) (j:=j) (r:=0) (n:=n) (s:=-1)
      (show 1 ∈ Icc 1 X from mem_Icc.mpr ⟨le_rfl,hx.le⟩)
    simpa only [tiltScore,h0,neg_one_mul,neg_sub] using h₁
end Core396

end
end

/-! ## Reduction -/
section
open Finset Filter
open scoped Classical Topology
noncomputable section
namespace Core396
def Geometry : Prop := ∀ d : ℕ, 2 ≤ d → ∃ C : ℝ, 0 ≤ C ∧
    ∀ᶠ j : ℕ in atTop, ∀ᶠ X : ℕ in atTop,
      ∑ t ∈ Icc 1 (X/j^6), residual j X t d ≤ C*(1/(j:ℝ)^2)*X

theorem rect_bound {k i L d : ℕ} (hi : i ≤ k) (hl : 2 ≤ L) (hd : L ≤ d)
    (law : Law L) (hg : Geometry) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ j : ℕ in atTop, ∀ᶠ X : ℕ in atTop,
       blockSum (score k L i d) j X ≤ B * (1/(j:ℝ)^2)*X := by
  obtain ⟨C,hC,h⟩ := hg d (hl.trans hd)
  refine ⟨C + 4164*(d+1:ℝ),by positivity,?_⟩
  filter_upwards [h,selection_bound hi law (d-1) (s:=1) (Or.inl rfl),
    selection_bound hi law 0 (s:=-1) (Or.inr rfl),eventually_ge_atTop (k+1)] with j h₁ h₂ h₃ hj
  filter_upwards [h₁,h₂,h₃,eventually_gt_atTop 1,eventually_ge_atTop ((k+2)*j^7),
    eventually_ge_atTop (((j+1)^6)^(d+1))] with X hg ha hb hx ht hX
  have hr : ∑ n ∈ Icc 1 (len k j X), residual j X (n+k) d ≤ C*(1/(j:ℝ)^2)*X := by
    let S := (Icc 1 (len k j X)).image (·+k)
    have hs : S ⊆ Icc 1 (X/j^6) := by
      intro m hm
      obtain ⟨n,hn,rfl⟩ := mem_image.mp hm
      obtain ⟨h₀,hu⟩ := mem_Icc.mp hn
      have hj0 : 0 < j := by omega
      have hle : X/(j+1)^6 ≤ X/j^6 := Nat.div_le_div_left (Nat.pow_le_pow_left (Nat.le_succ j) _) (by positivity)
      unfold len at hu
      exact mem_Icc.mpr (by omega)
    apply le_trans _ hg
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f:=fun t => residual j X t d) hs
      (fun _ _ _ => sum_nonneg fun _ _ => abs_nonneg _))
    exact le_of_eq (sum_image (f:=fun t => residual j X t d) (fun _ _ _ _ h => Nat.add_right_cancel h)).symm
  have hw := sum_le_sum (fun n hn => row_bound hi hd hj hx hX (n:=n) hn)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum] at hw
  apply (trim (by omega : 1 ≤ j) ht _ _ (by positivity : 0 ≤ (d+1:ℝ))
    (score_bound k L i d X hx)).trans
  unfold rect
  linarith [mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ (d+1:ℝ)),
    mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (d+1:ℝ))]

theorem excess_of_geometry (hg : Geometry) : Excess := by
  apply excess_of_layers
  intro k L hl law i hi d hd ε he
  simp_rw [signed_sum hi]
  exact from_blocks _ (d+1:ℝ) (by positivity) (score_bound k L i d)
    (rect_bound hi hl hd law hg) he
#print axioms excess_of_geometry
end Core396

end
end

/-! ## Grid -/
section
open Finset Filter
open scoped Classical Topology
noncomputable section
namespace Core396
def sector (p B v i : ℕ) := B*(v % p^(i+1))/p^(i+1)
def code (p B s v : ℕ) (i : Fin s) := sector p B v i.val
def wordsOf (s : ℕ) (S : Finset ℕ) := Fintype.piFinset (fun _ : Fin s => S)

lemma words_count (s : ℕ) (S : Finset ℕ) : #(wordsOf s S) = S.card^s := by
  simp [wordsOf,Fintype.card_piFinset]

lemma sector_lt {p B : ℕ} (hp : 0 < p) (hb : 0 < B) (v i : ℕ) :
    sector p B v i < B :=
  (Nat.div_lt_iff_lt_mul (pow_pos hp _)).mpr (Nat.mul_lt_mul_of_pos_left
    (Nat.mod_lt _ (pow_pos hp _)) hb)

lemma digit_range {p B : ℕ} (hp : 0 < p) (hb : 0 < B) (v i : ℕ) :
    let c := sector p B v i
    c*p/B ≤ digit p v i ∧ digit p v i - c*p/B < p/B+2 := by
  let c := sector p B v i
  let u := v % p^(i+1)
  let w := digit p v i
  have hu : u/p^i = w := by unfold u; rw [pow_succ,Nat.mod_mul_right_div_self]; rfl
  have e₁ : w*p^i ≤ u := hu ▸ Nat.div_mul_le_self u _
  have e₂ : u < p^i*(w+1) := by rw [← hu]; exact Nat.lt_mul_div_succ _ (pow_pos hp _)
  have e₃ : c*p^(i+1) ≤ B*u := Nat.div_mul_le_self _ _
  have e₄ : B*u < p^(i+1)*(c+1) := Nat.lt_mul_div_succ _ (pow_pos hp _)
  rw [pow_succ] at e₃ e₄
  have h₁ : c*p < B*(w+1) := by
    apply Nat.lt_of_mul_lt_mul_left (a:=p^i)
    linarith [Nat.mul_lt_mul_of_pos_left e₂ hb]
  have h₂ : w*B < c*p+p := by
    apply Nat.lt_of_mul_lt_mul_left (a:=p^i)
    linarith [Nat.mul_le_mul_left B e₁]
  have lo : c*p/B < w+1 := Nat.div_lt_of_lt_mul h₁
  have hi : w < c*p/B+p/B+2 := by
    apply Nat.lt_of_mul_lt_mul_left (a:=B)
    linarith [Nat.lt_mul_div_succ (c*p) hb,Nat.lt_mul_div_succ p hb]
  change c*p/B ≤ w ∧ w - c*p/B < p/B+2
  omega

theorem occupancy {p B s : ℕ} (hp : 0 < p) (hb : 0 < B) (S : Finset (Fin s → ℕ)) :
    #{v ∈ range (p^s) | code p B s v ∈ S} ≤ S.card * (p/B+2)^s := by
  let tag := fun v (i : Fin s) => digit p v i.val - code p B s v i * p / B
  rw [show (p/B+2)^s = #(wordsOf s (range (p/B+2))) by simp [words_count],← card_product]
  apply card_le_card_of_injOn (fun v => (code p B s v,tag v))
  · intro v hv
    exact mem_product.mpr ⟨(mem_filter.mp hv).2,Fintype.mem_piFinset.mpr fun i =>
      mem_range.mpr (digit_range hp hb v i.val).2⟩
  · intro v hv w hw he
    have hv' := mem_range.mp (mem_filter.mp hv).1
    have hw' := mem_range.mp (mem_filter.mp hw).1
    obtain ⟨e,g⟩ := Prod.mk.inj he
    have hh := decode (n:=v) (m:=w) (a:=0) (d:=s) hp
      (by simp [Nat.div_eq_of_lt hv',Nat.div_eq_of_lt hw']) (by
        intro i hi
        have hu := congrFun g ⟨i,hi⟩
        have hc := congrFun e ⟨i,hi⟩
        have ha := (digit_range hp hb v i).1
        have hb' := (digit_range hp hb w i).1
        simp only [tag,code,zero_add] at hu hc ⊢
        rw [hc] at ha hu
        omega)
    simpa using hh

end Core396

end
end

/-! ## Uniform -/
section
open Finset Filter
open scoped Classical Topology
noncomputable section
namespace Core396
def freq (s B : ℕ) (S : Finset (Fin s → ℕ)) (p : ℕ) : ℝ :=
  (#{v ∈ range (p^s) | code p B s v ∈ S}:ℝ)/(p:ℝ)^s

lemma freq_lt {s B : ℕ} (hb : 0 < B) (S : Finset (Fin s → ℕ)) {y : ℝ}
    (hy : (S.card:ℝ)/(B:ℝ)^s < y) : ∀ᶠ p in atTop, freq s B S p < y := by
  have ht : Tendsto (fun p : ℕ => (S.card:ℝ) * (1/(B:ℝ)+2*(1/(p:ℝ)))^s)
      atTop (𝓝 ((S.card:ℝ)/(B:ℝ)^s)) := by
    simpa [div_eq_mul_inv] using (((tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul 2
      |>.const_add (1/(B:ℝ))).pow s).const_mul (S.card:ℝ)
  filter_upwards [eventually_gt_atTop 0,ht.eventually (gt_mem_nhds hy)] with p hp he
  apply lt_of_le_of_lt _ he
  unfold freq
  have hh := (Nat.cast_le (α:=ℝ)).mpr (occupancy hp hb S)
  push_cast at hh
  apply (div_le_div_of_nonneg_right hh (by positivity)).trans
  rw [mul_div_assoc,← div_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply pow_le_pow_left₀ (by positivity)
  rw [add_div]
  refine add_le_add ?_ (by rw [← mul_div_assoc,mul_one])
  exact (div_le_div_of_nonneg_right (Nat.cast_div_le (α:=ℝ)) (by positivity)).trans
    (le_of_eq (by field_simp))

theorem freq_limit {s B : ℕ} (hb : 0 < B) (S : Finset (Fin s → ℕ))
    (hS : S ⊆ wordsOf s (range B)) :
    Tendsto (freq s B S) atTop (𝓝 ((S.card:ℝ)/(B:ℝ)^s)) := by
  apply tendsto_order.mpr
  refine ⟨?_,fun y hy => freq_lt hb S hy⟩
  intro y hy
  let T := wordsOf s (range B) \ S
  have he : (T.card:ℝ)/(B:ℝ)^s + (S.card:ℝ)/(B:ℝ)^s = 1 := by
    have hc : T.card + S.card = B^s := (card_sdiff_add_card_eq_card hS).trans (by simp [words_count])
    rw [← add_div,← Nat.cast_add,hc,Nat.cast_pow,div_self (by positivity)]
  filter_upwards [freq_lt hb T (show (T.card:ℝ)/(B:ℝ)^s < 1-y by linarith),
    eventually_gt_atTop 0] with p ht hp
  have hh : freq s B S p + freq s B T p = 1 := by
    have hg : (range (p^s)).filter (fun v => code p B s v ∈ T) =
        (range (p^s)).filter (fun v => code p B s v ∉ S) := by
      ext v
      have hm : code p B s v ∈ wordsOf s (range B) :=
        Fintype.mem_piFinset.mpr (fun i => mem_range.mpr (sector_lt hp hb v i))
      simp [T,hm]
    unfold freq
    rw [hg,← add_div,← Nat.cast_add,card_filter_add_card_filter_not,
        card_range,Nat.cast_pow,div_self (by positivity)]
  linarith
#print axioms freq_limit
end Core396

end
end

/-! ## PairLaw -/
section
open Finset Filter
open scoped Classical Topology
noncomputable section
namespace Core396
open RosetteWords
def clear (p s v q : ℕ) := ∀ a : Fin s, 2*(q*v % p^(a.val+1)) < p^(a.val+1)
def flag (p s v q : ℕ) : ℝ := if clear p s v q then 1 else 0
lemma sector_test {p r : ℕ} (hp : 0 < p) (hr : 0 < r) (v i q : ℕ) :
    sector p (2*(q*r)) v i % (2*r) < r ↔ 2*(q*v % p^(i+1)) < p^(i+1) := by
  unfold sector
  rw [← Nat.mod_mul_left_div_self,show 2*(q*r)=2*r*q by ring,Nat.mul_assoc (2*r) q,
    Nat.mul_mod_mul_left,Nat.mul_mod_mod,Nat.div_lt_iff_lt_mul (pow_pos hp _),
    show 2*r=r*2 by ring,Nat.mul_assoc r 2,Nat.mul_lt_mul_left hr]

lemma scalar_test {p q : ℕ} (hp : 0 < p) (_hq : 0 < q) (v i : ℕ) :
    sector p (2*q) v i % 2 < 1 ↔ 2*(q*v % p^(i+1)) < p^(i+1) := by
  simpa using sector_test hp (by decide : 0 < 1) v i q

def evenCells (q : ℕ) := (range q).image (2*·)
lemma even_mem (q c : ℕ) : c ∈ evenCells q ↔ c < 2*q ∧ c%2 < 1 := by
  rw [evenCells,mem_image]
  constructor
  · rintro ⟨a,ha,rfl⟩; have := mem_range.mp ha; omega
  · rintro ⟨h,h'⟩; exact ⟨c/2,mem_range.mpr (by omega),by omega⟩

theorem flag_limit (s : ℕ) {q : ℕ} (hq : 0 < q) :
    Tendsto (fun p : ℕ => (∑ v ∈ range (p^s), flag p s v q)/(p:ℝ)^s)
      atTop (𝓝 (((1:ℝ)/2)^s)) := by
  have hs : wordsOf s (evenCells q) ⊆ wordsOf s (range (2*q)) := by
    intro v hv
    exact Fintype.mem_piFinset.mpr fun i => mem_range.mpr
      ((even_mem _ _).mp (Fintype.mem_piFinset.mp hv i)).1
  have h := freq_limit (by positivity : 0 < 2*q) _ hs
  have hc : #(evenCells q)=q := by
    unfold evenCells; rw [card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_left (by decide : 0<2) h),card_range]
  have e : ((#(wordsOf s (evenCells q)):ℝ)/(2*q:ℕ)^s) = ((1:ℝ)/2)^s := by
    rw [words_count,hc,Nat.cast_pow,← div_pow]
    congr 1; push_cast; field_simp
  rw [e] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with p hp
  unfold freq
  rw [card_filter,Nat.cast_sum]
  congr 1
  apply sum_congr rfl
  intro v _
  have he : code p (2*q) s v ∈ wordsOf s (evenCells q) ↔ clear p s v q := by
    simp only [wordsOf,Fintype.mem_piFinset,even_mem,code,sector_lt hp (by positivity : 0 < 2*q),
      scalar_test hp hq,true_and,clear]
  simp only [he,flag,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]

theorem pair_limit (s : ℕ) {q r : ℕ} (hq : 0 < q) (hr : 0 < r) :
    Tendsto (fun p : ℕ => (∑ v ∈ range (p^s), flag p s v q * flag p s v r)/(p:ℝ)^s)
      atTop (𝓝 ((Fintype.card (Fin s → ↥(both q r)) : ℝ) / (2*(q:ℝ)*r)^s)) := by
  let B := 2*(q*r)
  have hb : 0 < B := by unfold B; positivity
  have hs : wordsOf s (both q r) ⊆ wordsOf s (range B) := by
    intro v hv
    exact Fintype.mem_piFinset.mpr fun i => (mem_filter.mp (Fintype.mem_piFinset.mp hv i)).1
  have h := freq_limit hb _ hs
  have e : ((#(wordsOf s (both q r)):ℝ)/(B:ℝ)^s) =
      (Fintype.card (Fin s → ↥(both q r)) : ℝ) / (2*(q:ℝ)*r)^s := by
    simp [words_count,B,mul_assoc]
  rw [e] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with p hp
  unfold freq
  rw [card_filter,Nat.cast_sum]
  congr 1
  apply sum_congr rfl
  intro v _
  have he : code p B s v ∈ wordsOf s (both q r) ↔ clear p s v q ∧ clear p s v r := by
    have ht (a : Fin s) : code p B s v a % (2*q) < q ↔ 2*(r*v % p^(a.val+1)) < p^(a.val+1) := by
      unfold code B; rw [Nat.mul_comm q r]; exact sector_test hp hq _ _ _
    have ht' (a : Fin s) : code p B s v a % (2*r) < r ↔ 2*(q*v % p^(a.val+1)) < p^(a.val+1) :=
      sector_test hp hr _ _ _
    have hb' (a : Fin s) : code p B s v a < 2*(q*r) := sector_lt hp hb _ _
    simp only [wordsOf,Fintype.mem_piFinset,both,mem_filter,mem_range,hb',true_and,ht,ht',forall_and,clear]
    exact and_comm
  simp only [he,flag,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  by_cases h₁ : clear p s v q <;> simp [h₁]
#print axioms pair_limit
end Core396

end
end

/-! ## Cov -/
section
open Finset Filter
open scoped Classical Topology
noncomputable section
namespace Core396
def centerBit (p s v q : ℕ) : ℝ := flag p s v q - ((1:ℝ)/2)^s
lemma square_le (p s v q : ℕ) : centerBit p s v q ^ 2 ≤ 1 := by
  have h := pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1:ℝ)/2 ≤ 1) (n:=s)
  have h' : 0 ≤ ((1:ℝ)/2)^s := by positivity
  unfold centerBit flag
  split <;> nlinarith
lemma cov_bound {j q r : ℕ} (hj : 2 ≤ j) (hq : q ∈ family j) (hr : r ∈ family j)
    (hne : q ≠ r) (s : ℕ) :
    ∀ᶠ p : ℕ in atTop, (∑ v ∈ range (p^s), centerBit p s v q * centerBit p s v r) ≤
      ((range (p^s)).card:ℝ)*((s+1:ℝ)/j^6) := by
  obtain ⟨hq₁,hq₂⟩ := mem_filter.mp hq
  obtain ⟨hr₁,hr₂⟩ := mem_filter.mp hr
  have hjq := (mem_Ioc.mp hq₁).1
  have hjr := (mem_Ioc.mp hr₁).1
  have hj' := Nat.le_self_pow (by decide : 6 ≠ 0) j
  have hh := pair_covariance ((Nat.coprime_primes hq₂ hr₂).mpr hne)
    (hq₂.eq_two_or_odd.resolve_left (by omega)) (hr₂.eq_two_or_odd.resolve_left (by omega)) s
  have h₁ : (j:ℝ)^6 ≤ 4*q*r := by
    have hx : j^6 ≤ 4*q*r := by nlinarith [hr₂.pos]
    exact_mod_cast hx
  have ht : (s:ℝ)/(4*q*r) < (s+1:ℝ)/j^6 := by
    apply lt_of_le_of_lt (div_le_div_of_nonneg_left (Nat.cast_nonneg s) (by positivity) h₁)
    gcongr; linarith
  let a := ((1:ℝ)/2)^s
  have hlim := (((pair_limit s hq₂.pos hr₂.pos).sub ((flag_limit s hq₂.pos).mul_const a)).sub
    ((flag_limit s hr₂.pos).const_mul a)).add_const (a*a)
  have hw := hlim.eventually (gt_mem_nhds
    (show _ < (s+1:ℝ)/j^6 by unfold a; linarith))
  filter_upwards [hw,eventually_gt_atTop 0] with p hw hp
  rw [card_range,Nat.cast_pow]
  simp only [centerBit,sub_mul,mul_sub,sum_sub_distrib,← sum_mul,← mul_sum,
    sum_const,nsmul_eq_mul,card_range,Nat.cast_pow]
  apply (div_le_iff₀' (by positivity : 0 < (p:ℝ)^s)).mp
  unfold a at hw
  have he : (p:ℝ)^s ≠ 0 := by positivity
  simp only [sub_div,mul_div_assoc]
  convert hw.le using 1
  field_simp
  ring

def diff (p s j v : ℕ) := |∑ q ∈ family j, centerBit p s v q|
def budget (s : ℕ) : ℝ := 5000*(s+1:ℝ)

theorem average_diff {j : ℕ} (hj : 2 ≤ j) (s : ℕ) :
    ∀ᶠ p : ℕ in atTop, ∑ v ∈ range (p^s), diff p s j v ≤
      (p:ℝ)^s * (budget s * (j:ℝ)^4) := by
  have hpair : ∀ᶠ p : ℕ in atTop, ∀ q ∈ family j, ∀ r ∈ family j, q ≠ r →
      (∑ v ∈ range (p^s), centerBit p s v q * centerBit p s v r) ≤
      ((range (p^s)).card:ℝ)*((s+1:ℝ)/j^6) := by
    refine (eventually_all_finset _).mpr fun q hq => (eventually_all_finset _).mpr fun r hr => ?_
    by_cases h : q = r
    · filter_upwards with p; exact fun hn => (hn h).elim
    exact (cov_bound hj hq hr h s).mono fun _ hh _ => hh
  filter_upwards [hpair] with p hp
  have h := variance (range (p^s)) (family j) (centerBit p s) ((s+1:ℝ)/j^6)
    (by positivity) (fun v _ q _ => square_le _ _ _ _) hp
  rw [card_range,Nat.cast_pow] at h
  have hj' : (1:ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
  have hn : (#(family j):ℝ) ≤ 63*j^5 := by exact_mod_cast family_card (by omega : 1 ≤ j)
  have hh : (#(family j):ℝ) + (#(family j):ℝ)^2*((s+1:ℝ)/j^6) + (j:ℝ)^8 ≤
      budget s * (j:ℝ)^8 := by
    unfold budget
    apply le_trans (add_le_add (add_le_add hn (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) hn 2) (by positivity : 0 ≤ (s+1:ℝ)/j^6))) le_rfl)
    rw [show (63*(j:ℝ)^5)^2*((s+1:ℝ)/j^6)=3969*(j:ℝ)^4*(s+1) by field_simp; ring]
    have h₄ := pow_le_pow_right₀ hj' (by decide : 4 ≤ 8)
    have h₅ := pow_le_pow_right₀ hj' (by decide : 5 ≤ 8)
    linarith [mul_le_mul_of_nonneg_right h₄ (Nat.cast_nonneg (α:=ℝ) s),
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) s) (by positivity : 0 ≤ (j:ℝ)^8)]
  have ht (v : ℕ) (_ : v ∈ range (p^s)) :
      diff p s j v*(j:ℝ)^4 ≤ (∑ q ∈ family j, centerBit p s v q)^2 + (j:ℝ)^8 := by
    unfold diff
    rw [← sq_abs]
    nlinarith [sq_nonneg (|∑ q ∈ family j, centerBit p s v q|-(j:ℝ)^4)]
  apply (mul_le_mul_iff_left₀ (by positivity : 0 < (j:ℝ)^4)).mp
  have he := sum_le_sum ht
  rw [← sum_mul,sum_add_distrib,sum_const,nsmul_eq_mul,card_range,Nat.cast_pow] at he
  linarith [mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (p:ℝ)^s)]
#print axioms average_diff
end Core396

end
end

/-! ## Turn -/
section
open Finset Filter
open scoped Classical Topology
noncomputable section
namespace Core396
def discrepancy (j s p t : ℕ) :=
  |(#(misses j t p s):ℝ) - toll (s+1) * (family j).card|

lemma period_eq {p : ℕ} (hp : 0 < p) (s j v : ℕ) :
    discrepancy j s p (p*v) = diff p s j (v%p^s) := by
  have eq (q : ℕ) :
      (∀ a : Fin s, 2*(q*(p*v)%p^(a.val+2)) < p^(a.val+2)) ↔ clear p s (v%p^s) q := by
    unfold clear
    apply forall_congr'
    intro a
    have hd : p^(a.val+1) ∣ p^s := pow_dvd_pow p a.isLt
    rw [show q*(p*v)=p*(q*v) by ring,pow_succ' p (a.val+1),Nat.mul_mod_mul_left,
      Nat.mul_left_comm 2 p,Nat.mul_lt_mul_left hp]
    rw [← Nat.mul_mod_mod q (v%p^s),Nat.mod_mod_of_dvd _ hd,Nat.mul_mod_mod]
  unfold discrepancy diff centerBit flag toll misses
  rw [card_filter,Nat.cast_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,Nat.add_sub_cancel,
    div_pow,one_pow]
  rw [mul_comm (G:=ℝ) (↑(family j).card)]
  congr 2
  apply sum_congr rfl
  intro q _
  simp only [eq,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]

lemma turn_bound {p : ℕ} (hp : 0 < p) (s j T : ℕ)
    (h : ∑ v ∈ range (p^s), diff p s j v ≤ (p:ℝ)^s * (budget s * (j:ℝ)^4)) :
    ∑ t ∈ divs p T, discrepancy j s p t ≤
      ((#(divs p T):ℝ) + (p:ℝ)^s) * (budget s * (j:ℝ)^4) := by
  let S := (range (T/p/p^s+1)) ×ˢ (range (p^s))
  let e := fun t : ℕ => (t/p/p^s,t/p%p^s)
  have he : Set.InjOn e (divs p T : Set ℕ) := by
    intro a ha b hb hab
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj hab
    have hh := Nat.div_add_mod (a/p) (p^s)
    rw [h₁,h₂,Nat.div_add_mod] at hh
    have h₃ := congrArg (p*·) hh
    simpa only [Nat.mul_div_cancel' (mem_filter.mp ha).2,Nat.mul_div_cancel' (mem_filter.mp hb).2] using h₃.symm
  have hs : (divs p T).image e ⊆ S := by
    intro x hx
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
    have hle := (mem_Icc.mp (mem_filter.mp ht).1).2
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
      (Nat.div_le_div_right (Nat.div_le_div_right hle))), mem_range.mpr (Nat.mod_lt _ (pow_pos hp s))⟩
  apply le_trans (sum_le_sum_of_injOn (g:=fun z : ℕ × ℕ => diff p s j z.2)
    e he hs (fun t ht => by
      have hh := period_eq hp s j (t/p)
      rw [Nat.mul_div_cancel' (mem_filter.mp ht).2] at hh; exact hh.le)
    (fun _ _ _ => abs_nonneg _))
  unfold S
  rw [sum_product]; dsimp only; rw [sum_const,nsmul_eq_mul,card_range]
  have hb : 0 ≤ budget s * (j:ℝ)^4 := by unfold budget; positivity
  apply (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)).trans
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hb
  exact_mod_cast (show (T/p/p^s+1)*p^s ≤ #(divs p T)+p^s by
    rw [add_mul,one_mul]
    exact Nat.add_le_add_right ((Nat.div_mul_le_self _ _).trans (divs_floor hp)) _)
#print axioms turn_bound
end Core396

end
end

/-! ## Band -/
section
open Finset Filter
open scoped Classical Topology
noncomputable section
namespace Core396
open Real Chebyshev
def annulus (X d : ℕ) := X.primesLE.filter (fun p => Nat.log p X = d)
lemma band_large {d : ℕ} {P : ℕ → Prop} (h : ∀ᶠ p in atTop, P p) :
    ∀ᶠ X in atTop, ∀ p ∈ annulus X d, P p := by
  obtain ⟨A,hA⟩ := eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop (A^(d+1))] with X hX p hp
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hp
  have ha := Nat.lt_pow_succ_log_self (Nat.mem_primesLE.mp h₁).2.one_lt X
  rw [h₂] at ha
  exact hA p (le_of_not_gt (fun hlt => ha.not_ge ((Nat.pow_le_pow_left hlt.le _).trans hX)))

lemma ends_small (s j : ℕ) :
    ∀ᶠ X in atTop, (∑ p ∈ annulus X (s+1), (p:ℝ)^s) * (j:ℝ)^6 ≤ log 4 * X := by
  have he : ∀ᶠ p : ℕ in atTop, (j:ℝ)^6 ≤ log (p:ℝ) :=
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  filter_upwards [band_large (d:=s+1) he,eventually_gt_atTop 0] with X hX hpos
  let P := annulus X (s+1)
  have hl := log_pos (by norm_num : (1:ℝ)<4)
  by_cases hn : P.Nonempty
  · let y := P.max' hn
    have hy := P.max'_mem hn
    have h₁ : (y:ℝ)^(s+1) ≤ X := by
      have hh : y^(s+1) ≤ X := by
        have hg : Nat.log y X = s+1 := (mem_filter.mp hy).2
        rw [← hg]
        exact Nat.pow_log_le_self y hpos.ne'
      exact_mod_cast hh
    have h₂ : ∑ p ∈ P, log p ≤ log 4 * y := by
      apply le_trans _ (theta_le_log4_mul_x (Nat.cast_nonneg y))
      rw [theta_eq_sum_primesLE_log]
      apply sum_le_sum_of_subset_of_nonneg
      · intro p hp
        exact Nat.mem_primesLE.mpr ⟨le_max' _ _ hp,
          (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2⟩
      · exact fun p _ _ => log_natCast_nonneg p
    rw [sum_mul]
    calc
      _ ≤ ∑ p ∈ P, (y:ℝ)^s * log p := by
        apply sum_le_sum
        intro p hp
        apply mul_le_mul _ (hX p hp) (by positivity) (by positivity)
        exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (le_max' _ _ hp)) _
      _ ≤ (y:ℝ)^s * (log 4 * y) := by rw [← mul_sum]; gcongr
      _ ≤ _ := by rw [pow_succ] at h₁; linarith [mul_le_mul_of_nonneg_left h₁ hl.le]
  · change (∑ p ∈ P, (p:ℝ)^s) * _ ≤ _
    rw [not_nonempty_iff_eq_empty.mp hn,sum_empty,zero_mul]
    positivity

lemma layer_eq {X t : ℕ} (ht : t ∈ Icc 1 X) (d : ℕ) :
    layer X t d = (annulus X d).filter (fun p => p ∣ t) := by
  ext p
  obtain ⟨h₀,h₁⟩ := mem_Icc.mp ht
  simp only [layer,annulus,mem_filter,Nat.mem_primeFactors,Nat.mem_primesLE]
  constructor
  · rintro ⟨⟨hp,h,_⟩,he⟩
    exact ⟨⟨⟨(Nat.le_of_dvd h₀ h).trans h₁,hp⟩,he⟩,h⟩
  · rintro ⟨⟨⟨_,hp⟩,he⟩,h⟩; exact ⟨⟨hp,h,by omega⟩,he⟩

theorem reorder {X T : ℕ} (hT : T ≤ X) (d : ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ t ∈ Icc 1 T, ∑ p ∈ layer X t d, f p t) =
    ∑ p ∈ annulus X d, ∑ t ∈ divs p T, f p t := by
  unfold divs
  simp_rw [sum_filter]
  rw [sum_comm (s:=annulus X d)]
  apply sum_congr rfl
  intro t ht
  obtain ⟨ha,hb⟩ := mem_Icc.mp ht
  rw [layer_eq (mem_Icc.mpr ⟨ha,hb.trans hT⟩),sum_filter]

lemma count_band {X T : ℕ} (hX : 1 < X) (hT : T ≤ X) (d : ℕ) :
    (∑ p ∈ annulus X d, (#(divs p T):ℝ)) ≤ T*((d:ℝ)+1) := by
  have e := reorder hT d (fun _ _ => (1:ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one] at e
  rw [← e]
  have h (t : ℕ) (ht : t ∈ Icc 1 T) : (#(layer X t d):ℝ) ≤ (d:ℝ)+1 := by
    obtain ⟨ha,hb⟩ := mem_Icc.mp ht
    exact_mod_cast layer_card d hX (mem_Icc.mpr ⟨ha,hb.trans hT⟩)
  exact (sum_le_sum h).trans_eq (by simp; ring)
#print axioms ends_small
end Core396

end
end

/-! ## Close -/
section
open Finset Filter
open scoped Classical Topology
noncomputable section
namespace Core396
open Real
theorem geometry : Geometry := by
  intro d hd
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
  let C := (((s+1:ℕ):ℝ)+1 + log 4) * budget s
  have h₀ := log_pos (by norm_num : (1:ℝ)<4)
  have hb : 0 < budget s := by unfold budget; positivity
  refine ⟨C,by unfold C; positivity,?_⟩
  filter_upwards [eventually_ge_atTop 2] with j hj
  have hj' : 0 < (j:ℝ) := by exact_mod_cast (show 0 < j by omega)
  filter_upwards [eventually_gt_atTop 1,ends_small s j,
      band_large (d:=s+1) (average_diff hj s)] with X hx hends hp
  let T := X/j^6
  have ht : T ≤ X := Nat.div_le_self _ _
  have e : (∑ t ∈ Icc 1 T, residual j X t (s+1)) =
      ∑ p ∈ annulus X (s+1), ∑ t ∈ divs p T, discrepancy j s p t := by
    exact reorder ht (s+1) (discrepancy j s)
  rw [e]
  have hg (p : ℕ) (h : p ∈ annulus X (s+1)) :=
    turn_bound (Nat.mem_primesLE.mp (mem_filter.mp h).1).2.pos s j T (hp p h)
  apply (sum_le_sum hg).trans
  rw [← sum_mul,sum_add_distrib]
  have h₁ : (T:ℝ) ≤ (X:ℝ)/j^6 := by
    have h := Nat.cast_div_le (m:=X) (n:=j^6) (α:=ℝ)
    rw [Nat.cast_pow] at h
    exact h
  have h₂ := (le_div_iff₀ (show 0 < (j:ℝ)^6 by positivity)).mpr hends
  have h₃ := (count_band hx ht (s+1)).trans
    (mul_le_mul_of_nonneg_right h₁ (by positivity))
  apply (mul_le_mul_of_nonneg_right (add_le_add h₃ h₂)
    (by positivity : 0 ≤ budget s * (j:ℝ)^4)).trans
  unfold C
  exact le_of_eq (by field_simp)

theorem excess : Excess := excess_of_geometry geometry
theorem coreGap : CoreGap := gap_of_excess excess
theorem rosetteH2 :
    OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R2_H2_R1_H2_R2_H2_R1_H2_R2.H2 :=
  h2_of_coreGap coreGap
#print axioms geometry
#print axioms excess
#print axioms coreGap
#print axioms rosetteH2

end Core396

end
end

#print Core396.Excess
#check Core396.excess
#check Core396.coreGap
#check Core396.rosetteH2
