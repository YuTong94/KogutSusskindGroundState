import KSVacuum.EllipticCoverEnergyFlowGrowth

/-!
# Unfolding an arbitrary infinite stencil around its own actual knot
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
variable {r : ℕ} {g f g' f' : AxisMap k} {j : Index}
  {B c α R t : ℝ} {a : Fin 3} {x y τ u v : ℤ}
  {X Y : VectorField Energy.Lattice 2}
open PeriodicGrid.Forms
variable {S : Finset Point} {v : Energy.Lattice} {U : Coeff}
variable (g f : AxisMap k) (τ x y : ℤ) (a b₀ : Bool) (V : Signal Energy.Lattice 2)

theorem Local.bound [NeZero N] (w : Local g f x y N) (U : Nodes N) :
    ‖(k:ℂ) * readC g f a b₀ (fun i j => node N U i j) x y‖ ≤
      16 * ‖cut (box k 4 ((g.t x:ZMod N),(f.t y:ZMod N))) U‖ := by
  obtain ⟨g',f',m,hm,_,wg,wf,M,P,A,B⟩ := w
  have q := stencil_supported_entry (M.entry P) a b₀ ((x:ZMod m),(y:ZMod m))
  simp only [anchor,knot_cast wg,knot_cast wf,A.1,B.1] at q
  have l := q.window (show Level k k 1 from ⟨g.large,le_rfl,mul_one _⟩) U
  rw [mul_one] at l
  rw [← A.read B,← periodic_complex wg wf]
  change ‖node m (stencil g' f' N m a b₀ U) x y‖ ≤ _
  rw [stencil_apply]
  exact l

def centered (N : ℕ) : Nodes N :=
  WithLp.toLp 2 fun z =>
    V (τ,(rep z).1 + g.t x,(rep z).2 + f.t y)

def periodic (N : ℕ) : Nodes N :=
  shiftBy (-((g.t x:ZMod N),(f.t y:ZMod N))) (centered g f τ x y V N)

theorem periodic_agrees {N : ℕ → ℕ} (l : Tendsto N atTop atTop) (i j : ℤ) :
    ∀ᶠ d in atTop, node (N d) (periodic g f τ x y V (N d)) i j = V (τ,i,j) := by
  filter_upwards [l.eventually (eventually_ge_atTop 1),
    l.eventually (eventually_ge_atTop (4*(i-g.t x).natAbs)),
    l.eventually (eventually_ge_atTop (4*(j-f.t y).natAbs))] with d p a b
  let : NeZero (N d) := ⟨by omega⟩
  change centered g f τ x y V (N d)
    (((i:ZMod (N d)),(j:ZMod (N d))) + -((g.t x:ZMod (N d)),(f.t y:ZMod (N d)))) = _
  change V (τ,((i:ZMod (N d)) + -(g.t x:ZMod (N d))).valMinAbs + g.t x,
    ((j:ZMod (N d)) + -(f.t y:ZMod (N d))).valMinAbs + f.t y) = _
  rw [← sub_eq_add_neg,← sub_eq_add_neg,← Int.cast_sub,← Int.cast_sub,small_rep a,
    small_rep b,sub_add_cancel,sub_add_cancel]

end Flow

end Energy

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
