import KSVacuum.GaugePairing

/-!
# Orthogonal penalty and coercivity for arbitrary readout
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

def projected (g f : AxisMap k) (m : ℕ) [NeZero m] (v : Nodes N) :=
  v - (LinearMap.range (adjoint (M g f N m))).starProjection v

include h p' a

theorem projected_coercive (Y : Fields N) (e : L g f N m Y = 0) :
    W k D c t Y ≤ coerceBound B *
      (‖A k D c t N Y‖ + ‖projected g f m (adjoint (G k D N) Y)‖) := by
  let S := LinearMap.range (adjoint (M g f N m))
  obtain ⟨u,z⟩ := S.starProjection_apply_mem (adjoint (G k D N) Y)
  have r := coercive h p' a Y u e
  rw [residual,z] at r
  exact (le_add_of_nonneg_right (norm_nonneg u)).trans r

theorem arbitrary_control (Y : Fields N) (u : Nodes m) :
    W k D c t Y + ‖u‖ ≤
    coerceBound B * (‖A k D c t N Y‖ + ‖residual g f D Y u‖) +
    (coerceBound B + 1) * H B * ‖L g f N m Y‖ := by
  let V := R g f m N (L g f N m Y)
  have v : W k D c t V ≤ H B * ‖L g f N m Y‖ := lift_field h p' a _
  have e : L g f N m (Y - V) = 0 := by rw [map_sub,show L g f N m V = _ from LR h p' _,sub_self]
  have z := coercive h p' a (Y-V) u e
  have w := W_add (k := k) (D := D) (c := c) (t := t) (Y-V) V
  rw [sub_add_cancel] at w
  have r : residual g f D (Y-V) u =
      residual g f D Y u - adjoint (G k D N) V := by rw [residual,residual,map_sub]; abel
  have d : ‖A k D c t N (Y-V)‖ + ‖residual g f D (Y-V) u‖ ≤
      ‖A k D c t N Y‖ + ‖residual g f D Y u‖ + H B * ‖L g f N m Y‖ := by
    rw [map_sub,r]
    unfold W at v
    linarith only [v,norm_nonneg V,norm_sub_le (A k D c t N Y) (A k D c t N V),
      norm_sub_le (residual g f D Y u) (adjoint (G k D N) V)]
  linarith only [w,z,v,mul_le_mul_of_nonneg_left d (coerce_nonneg B)]

end KSVacuum.Uneven.Slab
