import KSVacuum.EllipticCellGauge
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Absolute continuity of the physical work pairing
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open scoped InnerProductSpace ComplexConjugate
open LinearMap
variable {k N : ℕ} [NeZero N] {q z : Triple} {c p t τ : ℝ} {D : ℂ}
variable {P Q U V : Slice N} {i : Fin 3}
variable {Q' U' : Slice N}
open MeasureTheory
variable {Z : Finset (Site N)}
open Filter
variable {F D' : ℝ → Fields N}

theorem ac_of_derivative {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F G : ℝ → E} (h : ∀ t, HasDerivAt F (G t) t) (b : Continuous G) :
    AbsolutelyContinuousOnInterval F 0 1 := by
  have a : ContDiff ℝ 1 F := contDiff_one_iff_deriv.mpr
    ⟨fun t => (h t).differentiableAt,by rw [show deriv F = G from funext fun t => (h t).deriv]; exact b⟩
  exact a.contDiffOn.absolutelyContinuousOnInterval

theorem absolute_path (k : ℕ) (c : ℝ) (Q U : Slice N) :
    AbsolutelyContinuousOnInterval (fun t => path k c t Q U) 0 1 :=
  ac_of_derivative (fun t => path_deriv k c t Q U)
    (continuous_iff_continuousAt.mpr fun t => (drift_deriv k c t Q U).continuousAt)

theorem absolute_speed (k : ℕ) (c : ℝ) (i : Fin 3) (Q U : Slice N) :
    AbsolutelyContinuousOnInterval (fun t => slabVelocity k c t i Q U) 0 1 :=
  ac_of_derivative (fun t => slabVelocity_deriv k c t i Q U)
    ((continuous_const (y := ((c^2:ℝ):ℂ))).smul ((rotate k i N).continuous_of_finiteDimensional.comp
      (magnetic_continuous k c Q U)))

theorem absolute_component (a : Fin 3) (h : AbsolutelyContinuousOnInterval F 0 1) :
    AbsolutelyContinuousOnInterval (fun t => component a N (F t)) 0 1 :=
  (component a N).toContinuousLinearMap.lipschitzWith.comp_absolutelyContinuousOnInterval h

theorem absolute_sq {E : Type} [NormedAddCommGroup E] {u : ℝ → E} (a : AbsolutelyContinuousOnInterval u 0 1) :
    AbsolutelyContinuousOnInterval (fun t => ‖u t‖^2) 0 1 := by
  have b := lipschitzWith_one_norm.comp_absolutelyContinuousOnInterval a
  simp only [sq]
  exact b.mul b

theorem absolute_inner {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {u v : ℝ → E} (a : AbsolutelyContinuousOnInterval u 0 1)
    (b : AbsolutelyContinuousOnInterval v 0 1) :
    AbsolutelyContinuousOnInterval (fun t => (⟪u t,v t⟫_ℂ).re) 0 1 := by
  have w := (((absolute_sq (a.add b)).sub (absolute_sq a)).sub (absolute_sq b)).const_mul (1/2)
  apply w.congr
  intro t _
  change (1/2:ℝ) * ((‖u t + v t‖^2 - ‖u t‖^2) - ‖v t‖^2) = _
  rw [norm_add_sq (𝕜 := ℂ)]
  change 1/2 * (‖u t‖^2 + 2 * (⟪u t,v t⟫_ℂ).re + ‖v t‖^2 - ‖u t‖^2 - ‖v t‖^2) = _
  ring

def testWork (k : ℕ) (c : ℝ) (Q U : Slice N) (F : ℝ → Fields N) (t : ℝ) :=
  (pair2 (tangent (F t)) (speed k c t Q U)).re

theorem absolute_work (k : ℕ) (c : ℝ) (Q U : Slice N) (h : AbsolutelyContinuousOnInterval F 0 1) :
    AbsolutelyContinuousOnInterval (testWork k c Q U F) 0 1 := by
  have a (i : Fin 3) := absolute_inner (absolute_component i h) (absolute_speed k c i Q U)
  exact (a 0).add (a 1)

end KSVacuum.Uneven.Slab.Elliptic
