import KSVacuum.EllipticTraceDerivative

/-!
# Pointwise flux estimates with a common local energy density
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open scoped InnerProductSpace ComplexConjugate
open LinearMap
variable {k r m N : ℕ} [NeZero N] [NeZero m]
variable {B R α c t H : ℝ} {z y : Site N} {v : Nodes N} {M : Nodes N →ₗ[ℂ] Nodes m}
variable {P Q U V : Slice N} {a : Fin 3}
open MeasureTheory Hessian
variable {g f : AxisMap k} {D : Readback k N m}
variable {j l : Site m} {Z : Finset (Site N)}

theorem trace_algebra {x y z u : ℝ} (hc : 0 < c) (e : scale c ≤ B) (p : 0 ≤ u)
    (l : u ≤ 32*x + 32*y + 16*z) :
    u^2 ≤ 4096*B * (c⁻¹*(x^2+y^2)+c*z^2) := by
  have r := (scale_c hc).trans e
  have s := (inv_le_scale hc).trans e
  have a : (1:ℝ) ≤ B * c⁻¹ := by
    simpa only [mul_inv_cancel₀ hc.ne'] using mul_le_mul_of_nonneg_right r (inv_nonneg.mpr hc.le)
  have b : (1:ℝ) ≤ B*c := by
    simpa only [inv_mul_cancel₀ hc.ne'] using mul_le_mul_of_nonneg_right s hc.le
  apply (pow_le_pow_left₀ p l 2).trans
  have w : (32*x+32*y+16*z)^2 ≤ 4096*(x^2+y^2+z^2) := by
    linarith [sq_nonneg (32*x+32*y-16*z),sq_nonneg (x-y),sq_nonneg z]
  exact w.trans (by linarith [mul_le_mul_of_nonneg_right a (add_nonneg (sq_nonneg x) (sq_nonneg y)),mul_le_mul_of_nonneg_right b (sq_nonneg z)])

namespace Readback

def envelope (k : ℕ) (c t : ℝ) (Z : Finset (Site N)) (Q U : Slice N) :=
  32*‖cut Z (slabVelocity k c t 0 Q U)‖ + 32*‖cut Z (slabVelocity k c t 1 Q U)‖ +
    16*‖cut Z (magnetic k c t Q U)‖

theorem envelope_power (hc : 0 < c) (e : scale c ≤ B)
    {v : ℂ} (h : ‖v‖ ≤ envelope k c t Z Q U) :
    ‖v‖^2 ≤ 4096*B * cellPower k c t Z Q U :=
  trace_algebra hc e (norm_nonneg _) h

theorem Localized.ring (w : D.Localized j Z) (c t : ℝ) (Q U : Slice N) :
    ‖D.electricRing c t Q U j‖ ≤
      32*‖cut Z (slabVelocity k c t 0 Q U)‖ + 32*‖cut Z (slabVelocity k c t 1 Q U)‖ := by
  have r : Frame (Elliptic.east m) (Elliptic.north m) := .inl ⟨rfl,rfl⟩
  have s : (PlaneGrid m).d j j ≤ 1 := by simp [Grid.zero]
  rw [electricRing,PiLp.sub_apply,forward_east,forward_north]
  apply (norm_sub_le ..).trans
  apply (add_le_add (norm_sub_le ..) (norm_sub_le ..)).trans
  linarith only [w.edge (r.step j) 1 (slabVelocity k c t 1 Q U),
    w.edge (r.swap.step j) 0 (slabVelocity k c t 0 Q U),
    w.edge s 1 (slabVelocity k c t 1 Q U),w.edge s 0 (slabVelocity k c t 0 Q U)]

theorem Localized.flux (w : D.Localized j Z) (hk : 0 < k) (c t : ℝ) (Q U : Slice N)
    (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ‖(t-1) • D.electricRing c t Q U j + D.spatialFace k c t Q U j‖ ≤
      envelope k c t Z Q U := by
  apply (norm_add_le ..).trans
  refine add_le_add ?_ ?_
  · rw [norm_smul,Real.norm_eq_abs]
    have b : |t-1| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩
    exact (mul_le_of_le_one_left (norm_nonneg _) b).trans (w.ring ..)
  rw [D.spatial_read (Level.full hk),Complex.ofReal_one,one_smul]
  exact w j (by simp [Grid.zero]) true true _

end Readback

end KSVacuum.Uneven.Slab.Elliptic
