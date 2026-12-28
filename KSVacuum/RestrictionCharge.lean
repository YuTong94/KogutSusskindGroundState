import KSVacuum.ProductRestriction

/-!
# Logarithmic loss on any measurable region containing the product ball
-/

noncomputable section
open Finset Real MeasureTheory
namespace KSVacuum.Perturbed

variable {I : Type} [Fintype I] [DecidableEq I]
variable {z L R a : ℝ} {V : (I → ℝ) → ℝ} {x : I → ℝ} {s : Finset I} {i : I}
variable {S T : Set (I → ℝ)}

theorem small_log {d : ℝ} (p : 0 ≤ d) (h : d ≤ 1/2) :
    -log (1-d) ≤ 2*d := by
  have q : 0 < 1-d := by linarith
  have j := log_le_sub_one_of_pos (inv_pos.mpr q)
  rw [log_inv] at j
  apply j.trans
  rw [sub_le_iff_le_add,inv_le_iff_one_le_mul₀ q]
  nlinarith

theorem log_mass {b c d : ℝ} {n : ℕ} (p : 0 ≤ d) (h : d ≤ 1/2) (u : 0 < b)
    (g : (1-d)^n*b ≤ c) (e : c ≤ b) :
    0 < c ∧ 0 ≤ log b - log c ∧ log b - log c ≤ 2*n*d := by
  have a : 0 < 1-d := by linarith
  have w : 0 < (1-d)^n*b := by positivity
  have t := w.trans_le g
  refine ⟨t,sub_nonneg.mpr (log_le_log t e),?_⟩
  have l := log_le_log w g
  rw [log_mul (by positivity) u.ne',log_pow] at l
  linarith [mul_le_mul_of_nonneg_left (small_log p h) (Nat.cast_nonneg (α:=ℝ) n)]

namespace Potential
variable (h : Potential L V)
include h

theorem restrict (hz : 0 < z) (hr : 0 ≤ R)
    (hl : 4*L*z ≤ R) (hu : loss z R ≤ 1/2)
    (b : Metric.closedBall 0 R ⊆ S) :
    let Z := ∫ x, weight z V x
    let U := ∫ x in S, weight z V x
    0 < U ∧ 0 ≤ log Z - log U ∧ log Z - log U ≤ 2*Fintype.card I*loss z R := by
  intro Z U
  have p := h.product hz hr hl (by linarith) univ
  rw [region_univ hr,card_univ] at p
  have n : ∀ x, 0 ≤ weight z V x := fun _ => (exp_pos _).le
  have g := h.integrable hz
  refine log_mass (loss_pos ..).le hu (h.positive hz) (p.trans ?_) ?_
  · exact setIntegral_mono_set g.integrableOn (ae_of_all _ n) (Filter.Eventually.of_forall b)
  · exact setIntegral_le_integral g (ae_of_all _ n)

end Potential

end KSVacuum.Perturbed
