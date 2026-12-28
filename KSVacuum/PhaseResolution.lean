import KSVacuum.FourierTable

/-!
# Energy resolution from finite phase estimation

Place [0,B] inside the middle of a period using phase (E+B)/(4B).
All incorrect bins are separated from both ends of a Fourier peak.
A uniform estimate per bin suffices with a quadratic sample window.
-/

noncomputable section
open Finset
open scoped Classical
namespace KSVacuum.Measurement.Fourier

variable {M : ℕ} {δ x d B : ℝ}

theorem packet_bound (j : Fin M) (hδ : 0 < δ)
    (h : δ ≤ |offset x j|) (k : |offset x j| ≤ 1-δ) :
    ‖packet x j‖ ≤ 1/(2*δ) := by
  rw [le_div_iff₀ (by positivity)]
  have a := mul_le_mul_of_nonneg_left (chord h k hδ.le) (norm_nonneg (packet x j))
  have e : packet x j * (turn (offset x j)-1) = turn (M*offset x j)-1 := geometric _ _
  rw [← norm_mul,e] at a
  have t := a.trans (norm_sub_le _ _)
  rw [norm_turn,norm_one] at t
  linarith

def phase (B x : ℝ) := (x+B)/(4*B)
def read (B : ℝ) (j : Fin M) := 4*B*((j.val:ℝ)/M)-B

theorem far (j : Fin M) (hb : 0 < B) (hd : d ≤ B) (hx : 0 ≤ x) (hx' : x ≤ B)
    (h : ¬ |read B j - x| ≤ d) :
    d/(4*B) ≤ |offset (phase B x) j| ∧ |offset (phase B x) j| ≤ 1-d/(4*B) := by
  have p : 0 < (M:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt j.isLt
  have l : (j.val:ℝ)/M ≤ 1 := (div_le_one p).mpr (by exact_mod_cast j.isLt.le)
  have q : 0 ≤ (j.val:ℝ)/M := by positivity
  have a : 1/4 ≤ phase B x := by
    rw [phase,le_div_iff₀ (by positivity)]
    linarith
  have b : phase B x ≤ 1/2 := by
    rw [phase,div_le_iff₀ (by positivity)]
    linarith
  have v : d/(4*B) ≤ 1/4 := by rw [div_le_iff₀ (by positivity)]; linarith
  constructor
  · rw [div_le_iff₀ (by positivity),← abs_of_pos (by positivity : 0 < 4*B),← abs_mul]
    apply (not_le.mp h).le.trans_eq
    rw [abs_sub_comm]
    congr 1
    rw [read,offset,phase,sub_mul,div_mul_cancel₀ _ (by positivity)]
    ring
  · rw [offset,abs_le]
    constructor <;> linarith

def detector (hm : 0 < M) (B : ℝ) : Detector (Fin M) where
  value := read B
  amplitude x := amplitude (phase B x)
  unit x := amplitude_mass hm (phase B x)

theorem erroneous_bin (j : Fin M) (hb : 0 < B) (hd : 0 < d) (hd' : d ≤ B)
    (hx : 0 ≤ x) (hx' : x ≤ B) (h : ¬ |read B j - x| ≤ d) :
    ‖amplitude (phase B x) j‖ ≤ (2*B/d)/M := by
  obtain ⟨u,v⟩ := far j hb hd' hx hx' h
  rw [amplitude,norm_div,Complex.norm_natCast]
  exact div_le_div_of_nonneg_right ((packet_bound j (by positivity) u v).trans_eq
    (by field_simp; ring)) (Nat.cast_nonneg _)

theorem accuracy (hm : 0 < M) (hb : 0 < B) (hd : 0 < d) (hd' : d ≤ B)
    (hM : 200*B^2/d^2 ≤ M) (hx : 0 ≤ x) (hx' : x ≤ B) :
    (detector hm B).Accurate x d := by
  let q := (detector hm B).law x
  have a : 0 < (M:ℝ) := by positivity
  have e : q.prob (fun j => ¬ |read B j - x| ≤ d) ≤ 1/50 := by
    rw [Law.prob_sum]
    apply le_trans (b := ∑ _j : Fin M, ((2*B/d)/M)^2)
    · refine sum_le_sum fun j _ => ?_
      split
      · exact pow_le_pow_left₀ (norm_nonneg _) (erroneous_bin j hb hd hd' hx hx' ‹_›) _
      · positivity
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp
    rw [div_le_iff₀ (by positivity)] at hM
    linarith
  rw [q.complement] at e
  change 49/50 ≤ q.prob (fun j => |read B j - x| ≤ d)
  linarith

end KSVacuum.Measurement.Fourier
