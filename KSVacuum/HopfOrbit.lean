import KSVacuum.HopfAngles
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Averaging two independent phases by left and right translations
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Quaternion unitInterval
namespace KSVacuum.Quadrature.Hopf
open Haar

set_option maxRecDepth 8000

open Real

def azimuth (u : I) (x y : ℝ) := point u (2*π*x) (2*π*y)

theorem x_period (u : I) (x y : ℝ) : azimuth u (x+1) y = azimuth u x y := by
  apply Subtype.ext
  change pair u (2*π*(x+1)) _ = pair u (2*π*x) _
  simp [pair,mul_add]

theorem y_period (u : I) (x y : ℝ) : azimuth u x (y+1) = azimuth u x y := by
  apply Subtype.ext
  change pair u _ (2*π*(y+1)) = pair u _ (2*π*y)
  simp [pair,mul_add]

def left (x y : ℝ) := turn (π*(x+y))
def right (x y : ℝ) := turn (π*(x-y))

def orbit (x y : ℝ) (q : GroupQ) := left x y * q * right x y

theorem orbit_apply (u : I) (x y h k : ℝ) :
    orbit x y (azimuth u h k) = azimuth u (x+h) (y+k) := by
  unfold orbit left right azimuth
  rw [turn_left,turn_right]
  congr 1 <;> ring

theorem orbit_invariant (x y : ℝ) (f : GroupQ → ℝ) :
    (∫ q, f (orbit x y q) ∂probability) = ∫ q, f q ∂probability := by
  change ∫ q, (fun p => f (p * right x y)) (left x y * q) ∂probability = _
  rw [integral_mul_left_eq_self (fun p => f (p * right x y)),integral_mul_right_eq_self]

theorem unit_shift (f : ℝ → ℝ) (h : Function.Periodic f 1) (s : ℝ) :
    (∫ x : I, f (x+s)) = ∫ x : I, f x := by
  rw [unit_integral (fun x => f (x+s)),unit_integral f,intervalIntegral.integral_comp_add_right,
    zero_add,add_comm 1 s,h.intervalIntegral_add_eq s 0,zero_add]

theorem phases (q : GroupQ) : ∃ x y, q = azimuth (radius q) x y := by
  obtain ⟨x,y,h⟩ := parametrize q
  refine ⟨x/(2*π),y/(2*π),?_⟩
  rw [azimuth,mul_div_cancel₀ _ (by positivity),mul_div_cancel₀ _ (by positivity)]
  exact h

theorem average (q : GroupQ) (f : GroupQ → ℝ) :
    (∫ x : I, ∫ y : I, f (orbit x y q)) =
      ∫ x : I, ∫ y : I, f (azimuth (radius q) x y) := by
  obtain ⟨h,k,hq⟩ := phases q
  have r (x : I) : (∫ y : I, f (orbit x y q)) =
      ∫ y : I, f (azimuth (radius q) (x+h) y) := by
    refine Eq.trans ?_ (unit_shift (fun y => f (azimuth (radius q) (x+h) y)) ?_ k)
    · apply integral_congr_ae
      exact ae_of_all _ fun y => congrArg f (by rw [← orbit_apply,← hq])
    exact fun y => congrArg f (y_period _ _ _)
  simp_rw [r]
  apply unit_shift (fun x => ∫ y : I, f (azimuth (radius q) x y))
  intro x
  simp_rw [x_period]

end KSVacuum.Quadrature.Hopf
