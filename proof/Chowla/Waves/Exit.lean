/- Adapted from Vlado Vojdanovski, Ordinary Chowla, eb022d3b (Apache 2.0).
   Number Rosette project: positive dilation and cutoff-dependent letters. -/
module

public import Chowla.Waves.Short
public import Chowla.Ladder.Moments
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Removing the original band at the longer length -/

@[expose] public section
open Filter Finset
open scoped Topology
noncomputable section
open scoped Classical ComplexConjugate BigOperators
namespace Chowla.Wave
open Levels Levels.Harmonic Raise


open Law Band Ladder

variable {H h B : ℕ} {W : Waves} {a : Word} {X Y r δ : ℝ}


theorem weighted_sign [σr : Brush] (act : Holds ((range (2*H)).filter Nat.Prime)) {p : ℕ} (hp : p.Prime) (h : p < H) (n : ℕ) :
    weighted H (p*n) = weighted H n := by
  have he : markMean H 0 (p*n) = markMean H 0 n := by
    simp only [markMean,expect_eq_sum_div_card]
    congr 1
    refine sum_congr rfl fun q hq => ?_
    obtain ⟨⟨hh,_⟩,hpr⟩ := mem_primes.mp hq
    have hd : ¬ q ∣ p := fun hh' => by have := Nat.le_of_dvd hp.pos hh'; omega
    simp [Erase.mark,hpr.dvd_mul,hd]
  rw [weighted, weighted, he,act p (mem_filter.mpr ⟨mem_range.mpr (by omega),hp⟩)]

lemma singleton_mark {p : ℕ} (_hp : p.Prime) (n : ℕ) :
    mark {p} n = Erase.mark p n := by
  by_cases h : p ∣ n <;> simp [mark,mass,Erase.mark,h, Finset.filter_singleton]


theorem weighted_average [σr : Brush] (H : ℕ) (act : Holds ((range (2*H)).filter Nat.Prime)) (ha : Function.HasFiniteSupport a) :
    (ip (weighted H) a).re = 𝔼 p ∈ primes H, (ip plain (-(U {p} a))).re := by
  let f : ℕ → Word := fun p n => plain n * (Erase.mark p n : ℂ)
  have he (p) (hp : p ∈ primes H) : ip (f p) a = ip plain (-(U {p} a)) := by
    have hh : ∀ t ∈ ({p}:Finset ℕ), t.Prime := by simpa using primes_prime p hp
    have hf : ∀ t ∈ ({p}:Finset ℕ), ∀ n, plain (t*n) = plain n := by
      intro t ht n
      obtain rfl := mem_singleton.mp ht
      exact congrArg Complex.ofReal (act t (mem_filter.mpr ⟨mem_range.mpr (mem_primes.mp hp).1.2,(mem_primes.mp hp).2⟩) n)
    rw [ip_negative,← ip_mark hh ha hf]
    simp only [f,singleton_mark (primes_prime _ hp)]
  let S := (show (Function.support a).Finite from ha).toFinset
  have eq (g : Word) : (ip g a).re = ∑ n ∈ S, (g n * conj (a n) / (n:ℂ)).re := by
    rw [ip,tsum_eq_sum (s:=S) (fun n hn => ?_),Complex.re_sum]
    have he : a n = 0 := by simpa [S] using hn
    simp [he]
  rw [expect_eq_sum_div_card, ← sum_congr (s₂ := primes H) rfl
    (fun p hp => congrArg Complex.re (he p hp)),eq]
  simp_rw [eq]
  rw [sum_comm, sum_div]
  refine sum_congr rfl fun n _ => ?_
  simp only [weighted, markMean, expect_eq_sum_div_card, f,plain,
    Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.div_natCast_re,
    zero_mul,mul_zero,sub_zero,add_zero]
  simp only [div_eq_mul_inv,sum_mul]
  refine sum_congr rfl fun p _ => ?_
  ring


theorem exit_single [Brush] (hH : 0 < H) (hh : 0 < h) (hb : 2*h ≤ B) (hy : 0 < Y)
    (ha : InWindow Y 2 a) (hc : W.Aligned (B*H) 1 a) (p) (hp : p ∈ primes H) :
    (ip plain (-(U {p} a))).re ≤ 2 * best W plain (Y/H) h 3 := by
  obtain ⟨⟨h₁,h₂⟩,hpr⟩ := mem_primes.mp hp
  have hf : ∀ t ∈ ({p}:Finset ℕ), t.Prime := by simpa
  have hr : ∀ t ∈ ({p}:Finset ℕ), Y ≤ (t:ℝ) * (Y/H) ∧
      (t:ℝ) * (Y/H) ≤ Y * (2:ℝ)^(1:ℝ) := by
    intro t ht
    obtain rfl := (mem_singleton.mp ht).symm
    have h₁' : (H:ℝ) ≤ p := by exact_mod_cast h₁
    have h₂' : (p:ℝ) ≤ 2*H := by exact_mod_cast h₂.le
    rw [Real.rpow_one]
    constructor <;> field_simp <;> nlinarith
  have hw := ha.lower hf hr (by positivity) (by norm_num)
  have hlB : 0 < B := by omega
  have hlen : 0 < B*H := by positivity
  have hb' : ∀ t ∈ ({p}:Finset ℕ), 0 < t ∧ t*h ≤ B*H := by
    intro t ht
    rw [mem_singleton] at ht
    subst t
    exact ⟨hpr.pos,calc
      p*h ≤ 2*H*h := Nat.mul_le_mul_right h h₂.le
      _ = 2*h*H := by ring
      _ ≤ B*H := Nat.mul_le_mul_right H hb⟩

  have hlow := hc.lower_two hlen (fun p _ => weight_nonneg _ _)
    (sum_weight hf (singleton_nonempty _)) hb'
  rw [lowerAverage_band,mul_one] at hlow
  rw [show (2:ℝ)+1 = 3 by norm_num] at hw
  exact ip_le_cost_mul_best hh (fun n hn => hw n (by simpa using hn)) hlow.neg

theorem exit_bound [Brush] (act : Holds ((range (2*H)).filter Nat.Prime)) (hH : 0 < H) (hh : 0 < h) (hb : 2*h ≤ B) (hy : 0 < Y)
    (hp : (primes H).Nonempty) (hr : r ≤ 2) :
    best W (weighted H) Y (B*H) r ≤ 2 * best W plain (Y/H) h 3 := by
  apply best_le
  intro a ha hc
  rw [weighted_average H act ha.finite]
  exact expect_le hp (fun p hp => exit_single hH hh hb hy (ha.mono hy hr) hc p hp)


/-- Only one sufficiently good unweighted length is needed at each tolerance. -/
def PlainDecay [s : Tape] (A : Source) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ h : ℕ, 0 < h ∧
    ∀ c : ℝ, 1 ≤ c → ∀ᶠ Z : ℝ in atTop, ∀ N, Close c Z N →
      best A.system (@plain (s.atN N)) Z h 3 ≤ ε

/-- The weighted raising step at any fixed length ratio. -/
def Change (A : Source) : Prop :=
  ∀ δ : ℝ, Small δ → ∀ B : ℕ, 2 ≤ B →
    ∀ᶠ H : ℕ in atTop, (primes H).Nonempty ∧ ∀ᶠ X : ℝ in atTop,
      ∀ [_σr : Brush], Holds ((range (2*H)).filter Nat.Prime) → δ ≤ best A.system (weighted H) X H 1 →
        goal δ ≤ best A.system (weighted H) (B*X) (B*H) (target 1 δ)

theorem marked_of_plain [s : Tape] {A : Source} (h : PlainDecay A) (hc : Change A) :
    MarkedDecay A := by
  intro ε hε
  let δ : ℝ := min ε (1/1000)
  have hd : Small δ := ⟨by unfold δ; positivity,min_le_right ..⟩
  have hg := goal_pos δ
  obtain ⟨n,hn,hn'⟩ := h (goal δ/4) (by positivity)
  let B := 2*n
  have hb : 2 ≤ B := by unfold B; omega
  filter_upwards [hc δ hd B hb, eventually_gt_atTop 0] with H hH hH'
  have hBpos : 1 ≤ B := by omega
  have hb' : (0:ℝ) < B := by exact_mod_cast (show 0 < B by omega)
  have ht : Tendsto (fun X : ℝ => B*X/H) atTop atTop :=
    (tendsto_id.const_mul_atTop hb').atTop_div_const (by positivity)

  intro c hc
  let c' := ((B:ℝ)+H)*c
  have hc' : 1 ≤ c' := one_le_mul_of_one_le_of_one_le
    (by exact le_add_of_le_of_nonneg (by exact_mod_cast hBpos) (Nat.cast_nonneg _)) hc
  have acts : ∀ᶠ N in atTop, @Holds (s.atN N) ((range (2*H)).filter Nat.Prime) := by
    unfold Holds
    apply (eventually_all_finset _).mpr
    exact fun p hp => s.moves p (mem_filter.mp hp).2
  obtain ⟨M,hM⟩ := eventually_atTop.mp acts
  filter_upwards [hH.2, ht.eventually (hn' c' hc'), eventually_gt_atTop 0,
      eventually_ge_atTop (c*M)] with X hx hx' hx₀ hM' N hN
  have hMN : M ≤ N := by
    exact_mod_cast le_of_mul_le_mul_left (hM'.trans hN.1) (by linarith : 0 < c)
  let _ : Brush := s.atN N
  have hclose : Close c' (B*X/H) N := by
    have hh : (1:ℝ) ≤ H := by exact_mod_cast hH'
    have hbp : (1:ℝ) ≤ B := by exact_mod_cast hBpos
    have hc₀ : 0 < c := by linarith
    constructor
    · apply (div_le_self (by positivity) hh).trans
      exact (mul_le_mul_of_nonneg_left hN.1 hb'.le).trans (by
        unfold c'; linarith [show 0 ≤ (H:ℝ)*c*N by positivity])
    · apply hN.2.trans
      rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
      unfold c'
      nlinarith only [mul_le_mul_of_nonneg_right hbp (by positivity : 0 ≤ (H:ℝ)*c*X),
        show 0 ≤ (B:ℝ)^2*c*X by positivity]
  by_contra! hf
  have hin := hx (_σr:=s.atN N) (hM N hMN) ((min_le_left ..).trans hf.le)
  have hle := exit_bound (W := A.system) (hM N hMN) hH' hn (B := B) (le_refl (2*n))
    (show 0 < (B:ℝ)*X by positivity) hH.1
    (show target 1 δ ≤ 2 by unfold target; linarith [hd.square_small])
  have hsmall := hx' N hclose
  change best A.system plain (B*X/H) n 3 ≤ _ at hsmall
  linarith only [hin,hle,hsmall,hg]

end Chowla.Wave

