import KSVacuum.WeakGaussianVelocity
import KSVacuum.RectGaugeFields

/-!
# Simultaneous rotations of the flat free variation
-/

noncomputable section
open Real Finset MeasureTheory
open scoped Classical ENNReal
namespace KSVacuum.Weak.Gaussian

open Haar Haar.Forest Haar.Forest.Rect Atlas
open Haar.Forest.Rect.Mesh
open scoped Quaternion ContDiff
namespace Cells

open Linearized
variable {d n m l N M T : ℕ}
  [NeZero N] [NeZero M] [NeZero T] [NeZero n] [NeZero m] [NeZero l]
  (P : Mesh d N M T n m l) (w : Window d)

open Filter Topology

variable (Y : P.Residual → Color) (g : GroupQ) (e : Edge N M T)

theorem curve_turn {t : ℝ} (a : ‖t • Y‖ < w.free/2) :
    Linearized.curve P w (simultaneous g Y) t e =
      g * Linearized.curve P w Y t e * g⁻¹ := by
  let H : Vert n m l → GroupQ := fun _ => g⁻¹
  have b : changeFrame (1 : Edge n m l → GroupQ) H = 1 := by
    funext v
    simp [changeFrame,H]
  have r : P.moved H (t • Y) = t • simultaneous g Y := by
    funext i
    simp only [moved,rootFrame,H,inv_inv,Pi.smul_apply,map_smul,simultaneous_apply]
  have f := P.fields_frame H 1 w (t • Y) (P.trivial_mem w).1 a
  rw [b,r] at f
  unfold Linearized.curve
  rw [f,changeFrame,rootFrame,rootFrame]
  simp only [H,inv_inv]

theorem velocity_turn :
    Linearized.velocity P w (simultaneous g Y) e =
      adj g (Linearized.velocity P w Y e) := by
  have a := (Linearized.curve_tangent P w Y).rate e
  have b := (a.const_mul (g:ℍ)).mul_const ((g:ℍ)⁻¹)
  apply ((Linearized.curve_tangent P w (simultaneous g Y)).rate e).unique
  apply b.congr_of_eventuallyEq
  have c : Continuous (fun t : ℝ => ‖t • Y‖) := by fun_prop
  have d : ‖(0:ℝ) • Y‖ < w.free/2 := by
    rw [zero_smul,norm_zero]
    exact half_pos w.box.pos
  filter_upwards [c.continuousAt.eventually (gt_mem_nhds d)] with t ht
  rw [curve_turn P w Y g e ht,TreeChart.adjoint]
  rfl

theorem channel_embed : embed (channel P w e Y) = Linearized.velocity P w Y e :=
  congrFun (imaginary_colourField _ (Linearized.curve_tangent P w Y).real_zero) e

theorem channel_turn :
    channel P w e (simultaneous g Y) = Mesh.turn g (channel P w e Y) := by
  apply embed_injective
  rw [turn_embed,channel_embed,channel_embed,velocity_turn]

end Cells

end KSVacuum.Weak.Gaussian
