import KSVacuum.RestrictionCharge
import KSVacuum.LogThreshold

/-!
# The 49/100 margin gives the manuscript's exponential rate with no volume dependence
-/

noncomputable section
open Finset Real MeasureTheory
namespace KSVacuum.Perturbed

variable {I : Type} [Fintype I] [DecidableEq I]
variable {z L R a : ℝ} {V : (I → ℝ) → ℝ} {x : I → ℝ} {s : Finset I} {i : I}
variable {S T : Set (I → ℝ)}

def width (a z : ℝ) := a * z^((49:ℝ)/100)

theorem width_pos (ha : 0 < a) (hz : 0 < z) : 0 < width a z := by
  unfold width
  positivity

theorem margin_loss (hz : 0 < z) (a : ℝ) :
    loss z (width a z) = 2*Scales.tail (a^2/4) z := by
  unfold loss width Scales.tail Scales.q
  rw [mul_pow,← rpow_mul_natCast hz.le,
    show (49:ℝ)/100*(↑(2:ℕ):ℝ) = -(1/50)+1 by norm_num,rpow_add hz,rpow_one]
  congr 2
  field_simp

theorem threshold (L : ℝ) (ha : 0 < a) :
    Weak.small (fun z => 4*L*z ≤ width a z ∧ loss z (width a z) ≤ 1/2) := by
  have p := Weak.eventual_decay (c:=51/100) (by norm_num) (4*L) 0 ha
  have e : 0 < a^2/4 := by positivity
  have q := Weak.eventual_decay (c:=1) (by norm_num) (2*Scales.constant (a^2/4) 1) 0
    (ε:=1/2) (by norm_num)
  apply (p.and q).mono
  rintro z hz _ ⟨m,n⟩
  simp only [pow_zero,mul_one,rpow_one] at m n
  constructor
  · have t := mul_le_mul_of_nonneg_right m (rpow_nonneg hz.le ((49:ℝ)/100))
    rw [mul_assoc,← rpow_add hz,show (51:ℝ)/100+49/100 = 1 by norm_num,rpow_one] at t
    exact t
  · rw [margin_loss hz]
    have t := Scales.tail_le e hz 1
    rw [pow_one] at t
    linarith

theorem uniform (L : ℝ) (ha : 0 < a) :
    Weak.small (fun z => ∀ {I : Type} [Fintype I] [DecidableEq I]
      {V : (I → ℝ) → ℝ}, Potential L V → ∀ {S : Set (I → ℝ)},
      Metric.closedBall 0 (width a z) ⊆ S →
      let Z := ∫ x, weight z V x
      let U := ∫ x in S, weight z V x
      0 < U ∧ 0 ≤ log Z - log U ∧
        log Z - log U ≤ 4*Fintype.card I*Scales.tail (a^2/4) z) := by
  apply (threshold L ha).mono
  rintro z hz _ ⟨b,c⟩ I _ _ V h S s
  obtain ⟨p,q,e⟩ := h.restrict hz (width_pos ha hz).le b c s
  rw [margin_loss hz] at e
  exact ⟨p,q,e.trans_eq (by ring)⟩

end KSVacuum.Perturbed
