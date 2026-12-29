import KSVacuum.EllipticCoverEnergyFlowRead

/-!
# A supported sensor on a periodic square reads the translated cover image sum
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open MeasureTheory Filter LinearMap
open scoped InnerProductSpace ComplexConjugate Topology
variable {n b d k N m L : ℕ} {i j : ℤ}
namespace Exhaustion

open scoped ENNReal
namespace Energy

namespace Flow

open PeriodicGrid Fin.CommRing
variable {r : ℕ} {g f : AxisMap r} {U : Coeff} {B c α R t : ℝ}
  {i₀ : Fin 3} {x y τ u v : ℤ} {a b₀ : Bool}
variable [NeZero N] [NeZero m]

theorem translated_stencil (w : g.Repeats m N) (p : f.Repeats m N)
    (a b : Bool) (x y u v τ : ℤ) (s : Signal Energy.Lattice 1)
    (V : Nodes N) (h : ∀ i j : ℤ, square N s (τ,i,j) = V (i,j)) :
    scan g f a b x y u v τ (square N s) =
      stencil g f N m a b (gather {((u:ZMod N),(v:ZMod N))} V) (x,y) := by
  let W := gather {((u:ZMod N),(v:ZMod N))} V
  have t : (fun i j => square N s (τ,i+u,j+v)) = fun i j : ℤ => node N W i j := by
    funext i j
    rw [h,Int.cast_add,Int.cast_add]
    change _ = gather {((u:ZMod N),(v:ZMod N))} V (i,j)
    rw [gather_at,sum_singleton]
    rfl
  rw [scan,t,← periodic_complex w p]
  change _ = node m (stencil g f N m a b W) x y
  rw [stencil_apply]
  rfl

theorem Local.realize (w : Local g f x y N) (a b : Bool) (u v : ℤ) :
    ∃ (m : ℕ) (_ : NeZero m) (D : Nodes N →ₗ[ℂ] Nodes m),
      Supported D r (g.t x+u,f.t y+v) (x,y) ∧
      ∀ (s : Signal Energy.Lattice 1) (τ : ℤ) (V : Nodes N),
        (∀ i j : ℤ, square N s (τ,i,j) = V (i,j)) →
        scan g f a b x y u v τ (square N s) = D V (x,y) := by
  obtain ⟨g',f',m,hm,_,wg,wf,M,P,A,B⟩ := w
  let D := (stencil g' f' N m a b).comp (gather {((u:ZMod N),(v:ZMod N))})
  refine ⟨m,hm,D,?_,?_⟩
  · have e := support_shift (stencil_supported_entry (M.entry P) a b ((x:ZMod m),(y:ZMod m)))
      ((u:ZMod N),(v:ZMod N))
    simp only [anchor,knot_cast wg,knot_cast wf,A.1,B.1] at e
    exact e
  intro s τ V e
  rw [scan,← A.read B]
  exact translated_stencil wg wf a b x y u v τ s V e

end Flow

end Energy

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
