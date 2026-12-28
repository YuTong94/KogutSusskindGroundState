import KSVacuum.PenaltyPairings

/-!
# Control of the field on the null space of the actual readout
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

include h p'

theorem gradient_control (D : ℂ) (Y : Fields N) (u : Nodes m) (w : Nodes N)
    (e : M g f N m w = 0) :
    ‖G k D N w‖ ≤ 100*‖residual g f D Y u‖ + ‖Y-G k D N w‖ := by
  let v := G k D N w
  have z := pairing (g := g) (f := f) (D := D) Y u w
  rw [e,inner_zero_left,sub_zero] at z
  have r : ⟪v,v⟫_ℂ = ⟪w,residual g f D Y u⟫_ℂ - ⟪v,Y-v⟫_ℂ := by
    rw [inner_sub_right,z]
    unfold v
    abel
  apply cancel_square (by positivity)
  change ‖v‖^2 ≤ ‖v‖ * (100 * _ + ‖Y-v‖)
  rw [← norm_self,r]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_inner_le_norm _ _)
    (norm_inner_le_norm _ _)).trans ?_)
  have q : ‖w‖ ≤ 100 * ‖v‖ := scalar_control h p' D w e
  linarith only [mul_le_mul_of_nonneg_right q (norm_nonneg (residual g f D Y u))]

include a

theorem mass_control (Y : Fields N) (u : Nodes m) (e : L g f N m Y = 0) :
    ‖Y‖ ≤ 2*K B*‖A k D c t N Y‖ + 100*‖residual g f D Y u‖ := by
  obtain ⟨w,b,r⟩ := gauge_control h p' a Y e
  have z := norm_add_le (Y-G k D N w) (G k D N w)
  rw [sub_add_cancel] at z
  linarith only [z,gradient_control h p' D Y u w b,r]

def coerceBound (B : ℝ) := (1+4*H B)*(101+2*K B)

omit h p' a in
theorem coerce_nonneg (B : ℝ) : 0 ≤ coerceBound B := by
  have := H_nonneg B
  have := K_nonneg B
  unfold coerceBound
  positivity

theorem coercive (Y : Fields N) (u : Nodes m) (e : L g f N m Y = 0) :
    W k D c t Y + ‖u‖ ≤ coerceBound B * (‖A k D c t N Y‖ + ‖residual g f D Y u‖) := by
  let d := residual g f D Y u
  let x := A k D c t N Y
  have q : ‖Y‖ ≤ 2*K B*‖x‖+100*‖d‖ := mass_control h p' a Y u e
  have r : ‖adjoint (G k D N) Y‖ ≤ ‖d‖ + 3 * ‖u‖ := residual_bound h p' D Y u
  have b : ‖u‖ ≤ H B * (‖Y‖ + ‖d‖) := multiplier_control h p' a Y u
  have s : ‖Y‖ + ‖x‖ + ‖d‖ ≤ (101+2*K B)*(‖x‖+‖d‖) := by
    linarith only [q,norm_nonneg x,mul_nonneg (K_nonneg B) (norm_nonneg d)]
  change ‖Y‖ + ‖x‖ + ‖adjoint (G k D N) Y‖ + ‖u‖ ≤ coerceBound B * (‖x‖ + ‖d‖)
  unfold coerceBound
  linarith only [r,b,mul_le_mul_of_nonneg_left s (show 0 ≤ 1+4*H B by
    have := H_nonneg B; positivity),mul_nonneg (H_nonneg B) (norm_nonneg x)]

end KSVacuum.Uneven.Slab
