import KSVacuum.EllipticPeriodicInterior
import KSVacuum.EllipticPeriodicReadback

/-!
# Application of a local stencil to the sum over spatial images
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open MeasureTheory Filter LinearMap
open scoped InnerProductSpace ComplexConjugate Topology
variable {n b d k N m L : ℕ} {i j : ℤ}
namespace PeriodicGrid

open Exhaustion
open Fin.CommRing
variable {T M l : ℕ} [NeZero N] [NeZero T]
  {B c α R t H : ℝ} {a : Fin 3} {S : Fin T → Slice N} {P Q U V : Slice N}
open Exhaustion.Energy
variable [NeZero M] [NeZero L] (h : N ∣ L) (q : M ∣ L)
variable {r o : ℕ} [NeZero o] {D : Nodes L →ₗ[ℂ] Nodes o} {j₀ : Site o} {z : Site L}
  {v : Nodes L}

omit [NeZero o] in
theorem support_shift (s : Supported D r z j₀) (y : Site L) :
    Supported (D.comp (gather {y})) r (z+y) j₀ := by
  intro f
  rw [comp_apply]
  refine (s _).trans_eq ?_
  rw [sum_filter,sum_filter,← Equiv.sum_comp (Equiv.addRight y)
    (fun x => if (PlaneGrid L).d (z+y) x ≤ 4*r then ‖f x‖ else 0)]
  simp only [Equiv.coe_addRight,dist_translate,gather_at,sum_singleton]

theorem gather_sum (D : Nodes L →ₗ[ℂ] Nodes o) (J : Finset (Site L)) (v : Nodes L) (j₀ : Site o) :
    D (gather J v) j₀ = ∑ y ∈ J, D (gather {y} v) j₀ := by
  have t : gather J v = ∑ y ∈ J, gather {y} v := by
    apply PiLp.ext
    intro x
    simp only [gather_at,coe_sum,sum_singleton]
  rw [t,map_sum,coe_sum]

theorem gather_filter (hk : 0 < k) (p : k ≤ N) (b : k ≤ M) (u : 0 < α) (d : Fin T)
    (v : Nodes L) (H : ℝ) (hH : 0 ≤ H)
    (a : ∀ y : Site L, ‖D (gather {y} v) j₀‖ ≤ H * exp (-(α * separation k (0,0) (z+y) d))) :
    ‖D (gather (copies h q) v) j₀‖ ≤ H * budget α * exp (-(α/2) * cyclic k (clock d,projection h q z)) := by
  rw [gather_sum]
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun y _ => a y)).trans ?_)
  rw [← mul_sum,mul_assoc]
  exact mul_le_mul_of_nonneg_left (image_weight h q hk p b u d z) hH

end PeriodicGrid

end KSVacuum.Uneven.Slab.Elliptic
