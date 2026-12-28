import KSVacuum.TimePolynomial
import KSVacuum.FourierChord

/-!
# Vanishing outside the band on an arbitrary time circle with a frequency offset
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab

variable {x y p c t : ℝ}
open scoped ComplexConjugate

variable {k m N : ℕ} [NeZero m] [NeZero N] {g f : AxisMap k}
    (h : g.Regular m N) (p' : f.Regular m N)

open scoped InnerProductSpace
open LinearMap

variable {D : ℂ} {B : ℝ} (a : Parameters D c t B)

variable {D' : ℂ} {t' : ℝ} (a' : Parameters D' c t' B) {τ σ : ℝ}

open KSVacuum.Measurement.Fourier
variable {T n : ℕ}

def timeDistance (d : Fin T) := min d.val (T-d.val)

def angle (σ : ℝ) (i : Fin T) := σ + 2*π*(i.val/T:ℝ)
def phaseAt (d i : Fin T) := turn (i.val*(-(d.val:ℝ)/T))

theorem turn_int (j : ℤ) : turn j = 1 := by
  rcases j with m|m
  · exact turn_integer m
  change turn (↑(-↑(m+1):ℤ)) = 1
  rw [Int.cast_neg,Int.cast_natCast,turn_neg,turn_integer,map_one]

theorem phase_char (d i : Fin T) (σ : ℝ) (j : ℤ) :
    phaseAt d i * character j (angle σ i) =
      character j σ * turn (i.val*((j-d.val:ℝ)/T)) := by
  simp only [phaseAt,character,wave,turn,angle,← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem char_cancel (d : Fin T) (e : n < timeDistance d) (σ : ℝ)
    (j : ℤ) (l : -(n:ℤ) ≤ j) (b : j ≤ n) :
    ∑ i : Fin T, phaseAt d i * character j (angle σ i) = 0 := by
  simp only [phase_char,← mul_sum]
  suffices ∑ i : Fin T, turn (i.val*((j-d.val:ℝ)/T)) = 0 by rw [this,mul_zero]
  have hp : 0 < (T:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt d.isLt)
  unfold timeDistance at e
  have q : -(T:ℝ) < (j:ℝ)-d.val := by
    exact_mod_cast (show -(T:ℤ) < j-d.val by omega)
  have s : (j:ℝ) - d.val < 0 := by exact_mod_cast (show j-(d.val:ℤ) < 0 by omega)
  have v := turn_ne_one (div_neg_of_neg_of_pos s hp).ne
    (by rw [abs_of_neg (div_neg_of_neg_of_pos s hp),← neg_div,div_lt_iff₀ hp]; linarith)
  have a := geometric T ((j-d.val:ℝ)/T)
  rw [mul_div_cancel₀ _ hp.ne',sub_eq_add_neg,turn_add,turn_neg,turn_int,turn_integer,
    map_one,mul_one,sub_self] at a
  exact (mul_eq_zero.mp a).resolve_right (sub_ne_zero.mpr v)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

def coefficient (σ : ℝ) (d : Fin T) (u : ℝ → E) :=
  (T:ℂ)⁻¹ • ∑ i : Fin T, phaseAt d i • u (angle σ i)

theorem Band.vanish {u : ℝ → E} (a : Band n u) (σ : ℝ) (d : Fin T)
    (e : n < timeDistance d) : coefficient σ d u = 0 := by
  unfold coefficient
  suffices ∑ i : Fin T, phaseAt d i • u (angle σ i) = 0 by rw [this,smul_zero]
  induction a with
  | term j l b x =>
    simp only [smul_smul,← sum_smul,char_cancel d e σ j l b,zero_smul]
  | add _ _ r s => simp only [smul_add,sum_add_distrib,r,s,add_zero]
  | scale b _ r => simp only [smul_comm _ b,← smul_sum,r,smul_zero]

end KSVacuum.Uneven.Slab
