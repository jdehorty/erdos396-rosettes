/- Adapted from Vlado Vojdanovski, Ordinary Chowla, eb022d3b (Apache 2.0).
   Number Rosette project: positive dilation and cutoff-dependent letters. -/
module

public import Chowla.Waves.Moving
public import Chowla.Ladder.Deck
public import Chowla.Law.Jensen
public import Chowla.Law.Band
public import Chowla.Ladder.Deck
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # From aligned harmonic tests to ordinary maximal means -/

@[expose] public section
open Filter Finset
open scoped Topology
noncomputable section
open scoped Classical ComplexConjugate BigOperators
namespace Chowla.Wave
open Levels Levels.Harmonic Raise


open Law

open Ladder
/-- Small initial segments are charged by their length. The sampled row N
does not change when we halve the endpoint. -/
theorem I_of_upper_half (u : Cut) (b : ℕ) (G : Obs) (hG : Bdd G)
    {K : ℝ} (hk : 0 ≤ K)
    (h : ∀ c : ℝ, 1 ≤ c → ∀ᶠ X : ℕ in atTop, ∀ N : ℕ, Close c X N →
      ∀ M : ℕ, 2*X ≤ M → M ≤ 2*X+1 →
      (∑ x ∈ Ico X M, G N (x+1)) ≤ K*X) :
    Law.I u b G ≤ K*b := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨B,hB⟩ := hG
  have hB₀ := (abs_nonneg _).trans (hB 0 0)
  obtain ⟨k,hk'⟩ := exists_nat_gt (max (max 1 (b:ℝ)) (3*B/ε))
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hk'
  have hk₀ : 1 < (k:ℝ) := (le_max_left ..).trans_lt h₁
  have hbk : b ≤ k := by exact_mod_cast ((le_max_right ..).trans_lt h₁).le
  have hkp : 0 < k := by exact_mod_cast (zero_lt_one.trans hk₀)
  obtain ⟨M₀,hM⟩ := eventually_atTop.mp (h k hk₀.le)
  apply le_of_tendsto (tendsto_I u b ⟨B,hB⟩)
  filter_upwards [(eventually_ge_atTop ((M₀+1)*k)).filter_mono u.large] with N hN
  have hpos : 0 < N := lt_of_lt_of_le (by positivity) hN
  have haux : ∀ M : ℕ, M ≤ b*N →
      (∑ i ∈ range M, G N (i+1)) ≤ K*M + ε*N := by
    intro M
    induction M using Nat.strong_induction_on with
    | h M ih =>
      intro hm
      by_cases hsmall : M ≤ 3*(N/k)
      · refine (sum_le_card_nsmul _ _ B (fun i _ => (le_abs_self _).trans (hB _ _))).trans ?_
        rw [card_range,nsmul_eq_mul]
        apply le_add_of_nonneg_of_le (by positivity)
        have h₃ : (M:ℝ)*k ≤ 3*N := by
          exact_mod_cast ((Nat.mul_le_mul_right k hsmall).trans (by
            rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 3 (Nat.div_mul_le_self N k)))
        rw [div_lt_iff₀ hε] at h₂
        linarith only [mul_le_mul_of_nonneg_left h₂.le (Nat.cast_nonneg (α:=ℝ) M),
          mul_le_mul_of_nonneg_left h₃ hε.le]
      let X := M/2
      have hx : N/k < X := by
        have h₄ : 0 < N/k := Nat.div_pos (by nlinarith) hkp
        unfold X
        omega
      have hle : M₀ ≤ X := le_trans ((Nat.le_div_iff_mul_le hkp).mpr
        (show M₀*k ≤ N by rw [Nat.add_mul] at hN; omega)) (by omega)
      have hxM : X < M := by unfold X; omega
      have hc : Close k X N := by
        constructor
        · exact_mod_cast (hxM.le.trans (hm.trans (Nat.mul_le_mul_right N hbk)))
        · exact_mod_cast (show N ≤ k*X by rw [Nat.mul_comm]; exact
            ((Nat.div_lt_iff_lt_mul hkp).mp (by omega : N/k < X)).le)
      have h₅ := hM X hle N hc M (by unfold X; omega) (by unfold X; omega)
      rw [← sum_range_add_sum_Ico (fun i => G N (i+1)) hxM.le]
      have h₆ : 2*(X:ℝ) ≤ M := by exact_mod_cast (show 2*X ≤ M by unfold X; omega)
      linarith only [h₅,ih X hxM (hxM.le.trans hm),mul_le_mul_of_nonneg_left h₆ hk]
  rw [raw,div_le_iff₀ (by positivity : 0 < (N:ℝ))]
  exact (haux _ le_rfl).trans_eq (by push_cast; ring)

/-- The arithmetic weight used at the detection scale. -/
def weighted [σr : Brush] (P : ℕ) : Word := fun n => ↑(markMean P 0 n * σr.y n)

variable [δr : Tape]
def fieldRow (N n : ℕ) : ℝ := (δr.atN N).y n

theorem field_bdd : Bdd fieldRow := ⟨1, fun N n => (δr.atN N).bounded n⟩

def scores {D : Type*} [Fintype D] [Nonempty D] (P : ℕ)
    (U : D → ℤ → ℂ) : Obs :=
  waveMax (fun d i => conj (U d (i:Fin P).val)) (markMean P) fieldRow


variable {D : Type*} [Fintype D] [Nonempty D] {A : Source} {P : ℕ} {U : D → ℤ → ℂ}

theorem scores_realized (hU : ∀ d, U d ∈ A.tests) (N x : ℕ) (P : ℕ) :
    ∃ w : Word, plant x P w ∈ A.system.atoms ∧
      ∑ i : Fin P, @weighted (δr.atN N) P (x+i.val+1)*conj (w i.val) = (scores P U N (x+1) : ℂ) := by
  let W : D → Fin P → ℂ := fun d i => conj (U d i.val)
  let a : Fin P → ℝ := waveWord (markMean P) fieldRow N (x+1)
  let d := waveIndex W a
  let z := waveSum (W d) a
  refine ⟨_, A.plant (hU d) (c := conj (alignPhase z)) (by simp) x P, ?_⟩
  change _ = (‖z‖:ℂ)
  rw [← alignPhase_mul z]
  conv_rhs => arg 2; unfold z waveSum
  rw [Finset.mul_sum]
  refine sum_congr rfl (fun i _ => ?_)
  dsimp only [weighted, W, a, waveWord,fieldRow,markMean]
  rw [show x + i.val + 1 = x + 1 + i.val by omega, map_mul, starRingEnd_self_apply]
  ring

theorem scores_bdd (U : D → ℤ → ℂ) (P : ℕ) :
    Bdd (scores P U) := by
  exact Bdd.waveMax (show Bdd (markMean P) from ⟨2*P,markMean_bound P⟩) field_bdd (fun d (i:Fin P) => conj (U d i.val))


theorem scores_bound (hU : ∀ d, U d ∈ A.tests) (hP : 0 < P)
    (u : Cut) (b : ℕ) {ε : ℝ} (he : 0 ≤ ε)
    (hb : ∀ c : ℝ, 1 ≤ c → ∀ᶠ Z : ℝ in atTop, ∀ N, Close c Z N →
      best A.system (@weighted (δr.atN N) P) Z P 1 ≤ ε) :
    Law.I u b (scores P U) ≤ 6*ε*P*b := by
  refine I_of_upper_half _ _ _ (scores_bdd U P) (by positivity) ?_
  intro c hc
  obtain ⟨Z,hZ⟩ := eventually_atTop.mp (hb (2*c) (by linarith))
  filter_upwards [eventually_ge_atTop P, tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop Z)] with X hX hX' N hN M h1 h2
  let _ : Brush := δr.atN N
  choose w hw hval using (fun x => scores_realized hU N x P)
  have hc' : Close (2*c) (3*(X:ℝ)/2) N := by
    constructor <;> linarith [hN.1,hN.2,mul_nonneg (zero_le_one.trans hc) (Nat.cast_nonneg (α:=ℝ) X)]
  have hs : ∀ x ∈ Ico X M, X ≤ x ∧ x < 2*X+1 := by
    intro x hx
    exact ⟨(mem_Ico.mp hx).1, (mem_Ico.mp hx).2.trans_le h2⟩
  have h := moving_to_best (Ico X M) hX hP hs w (fun x _ => hw x) (weighted P)
  simp only [hval, ← Complex.ofReal_sum, Complex.ofReal_re] at h
  have hp : 0 ≤ (X:ℝ) := by positivity
  refine h.trans ((mul_le_mul_of_nonneg_left
    (hZ _ (by linarith : Z ≤ 3*(X:ℝ)/2) N hc') (by positivity)).trans ?_)
  exact le_of_eq (by ring)


/-- Vanishing uniformly over lengths tending to infinity, after the time limit. -/
def MarkedDecay (A : Source) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ P : ℕ in atTop,
    ∀ c : ℝ, 1 ≤ c → ∀ᶠ Z : ℝ in atTop, ∀ N, Close c Z N →
      best A.system (@weighted (δr.atN N) P) Z P 1 ≤ ε

theorem MarkedDecay.maximal (h : MarkedDecay A) (u : Cut) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ P : ℕ in atTop,
    ∀ (d : ℕ) (U : Fin (d+1) → ℤ → ℂ), (∀ i, U i ∈ A.tests) →
      Law.I u (2*P) (scores P U) ≤ η * P^2 := by
  filter_upwards [h (η/12) (by positivity), eventually_gt_atTop 0] with P hp hP
  intro d V hV
  refine (scores_bound hV hP u (2*P) (by positivity) hp).trans ?_
  push_cast
  exact le_of_eq (by ring)

end Chowla.Wave

