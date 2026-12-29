import KSVacuum.EllipticCoverSpectrumSlab
import KSVacuum.EllipticDivergence

/-!
# Real-space adjoints of the periodic derivatives
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open MeasureTheory Filter LinearMap
open scoped InnerProductSpace ComplexConjugate Topology
variable {n b d k N m L : ℕ} {i j : ℤ}
namespace Exhaustion

variable [NeZero N] {a : Fin 3} {U : PlaneC} {c H : ℝ} {V : Coeff}

theorem adjoint_parts (k : ℕ) (a : Fin 3) (e : Site N)
    (h : ∀ (u : Nodes N) (z : Site N), difference k a N u z = k * (u (z + e) - u z))
    (v : Nodes N) (z : Site N) :
    adjoint (difference k a N) v z = k * (v (z - e) - v z) := by
  let w : Nodes N := WithLp.toLp 2 (fun z => k * (v (z-e) - v z))
  suffices adjoint (difference k a N) v = w from congrArg (fun f : Nodes N => f z) this
  apply ext_inner_left ℂ
  intro u
  rw [adjoint_inner_right,PiLp.inner_apply,PiLp.inner_apply]
  let f := fun x : Site N => (k:ℂ) * v (x-e) * conj (u x)
  have d : ∑ x, f (x+e) = ∑ x, f x := Equiv.sum_comp (Equiv.addRight e) f
  apply eq_of_sub_eq_zero
  apply Eq.trans _ (sub_eq_zero.mpr d)
  rw [← sum_sub_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  simp only [RCLike.inner_apply,h,w,f,add_sub_cancel_right,
    map_mul,map_sub,map_natCast]
  ring

theorem minus_x (k : ℕ) (v : Nodes N) (x y : ZMod N) :
    adjoint (difference k 0 N) v (x,y) = k * (v (x-1,y) - v (x,y)) := by
  have q (u : Nodes N) (z : Site N) :
      difference k 0 N u z = k * (u (z+east N)-u z) := by
    rw [show z+east N = (z.1+1,z.2) by ext <;> simp [east]]
    rfl
  simpa [east] using adjoint_parts k 0 (east N) q v (x,y)

theorem minus_y (k : ℕ) (v : Nodes N) (x y : ZMod N) :
    adjoint (difference k 1 N) v (x,y) = k * (v (x,y-1) - v (x,y)) := by
  have q (u : Nodes N) (z : Site N) :
      difference k 1 N u z = k * (u (z+north N)-u z) := by
    rw [show z+north N = (z.1,z.2+1) by ext <;> simp [north]]
    rfl
  simpa [north] using adjoint_parts k 1 (north N) q v (x,y)

theorem rotate_x (k : ℕ) (v : Nodes N) :
    rotate k 0 N v = -adjoint (difference k 1 N) v := by
  apply (freq N).injective
  funext x y
  rw [rotate_at,map_neg,adjoint_diff]
  simp [rotated]

theorem rotate_y (k : ℕ) (v : Nodes N) :
    rotate k 1 N v = adjoint (difference k 0 N) v := by
  apply (freq N).injective
  funext x y
  rw [rotate_at,adjoint_diff]
  rfl

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
