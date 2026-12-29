import KSVacuum.EllipticCoverEnergyFlowSeriesPower

/-!
# Half-open cells on a periodic axis are actual fundamental intervals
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

open PeriodicGrid PeriodicGrid.Forms Fin.CommRing
variable {T M l : ℕ} {g f g' f' : AxisMap k} {j : Index} {v : Energy.Lattice}
  {B c α γ J K t : ℝ} {a : Fin 3} {x y τ : ℤ}
  {X Y : VectorField (Rect T N M) 2}
variable [NeZero T] [NeZero N] [NeZero M] [NeZero m] [NeZero l]
  (h : g.Repeats m N) (q : f.Repeats l M)
  (z : CompleteGrid g f c B α) (hc : 0 < c) (D : Responses g f c)
  (fam : Family g f m l N M c B α) (e : scale c ≤ B) (w : Rate B α)
  (U : Forms.Columns g f T m l N M c) (F : Data T m l)

def withinCell (g : AxisMap k) (x : ℤ) := Ico 0 (g.t (x+1)-g.t x)

include h

omit [NeZero m] in
theorem offset_member {u : ℤ} (hu : u ∈ withinCell g x) :
    cellIndex g m ((u+g.t x:ℤ) : ZMod N) = (x:ZMod m) := by
  rw [withinCell,mem_Ico] at hu
  rw [cell_cast h,g.cell_eq (j := x) (by omega) (by omega)]

omit [NeZero m] in
theorem offset_exists {u : ZMod N} (hu : cellIndex g m u = (x:ZMod m)) :
    ∃ i ∈ withinCell g x, (↑(i+g.t x):ZMod N) = u := by
  obtain ⟨d,p⟩ := differ (show (x:ZMod m) = g.cell u.val from hu.symm)
  have t := g.cell_spec u.val
  rw [← p,shifted_knot h,add_right_comm x (d*m) 1,shifted_knot h] at t
  refine ⟨(u.val:ℤ) - (g.t x + d*N),mem_Ico.mpr (by omega),?_⟩
  simp

theorem offset_inj : Set.InjOn (fun z : ℤ => (↑(z + g.t x):ZMod N)) (withinCell g x) := by
  have b := g.increasing.monotone (show x+1 ≤ x+m by have := NeZero.pos m; omega)
  rw [h.knot] at b
  have v (z : ℤ) (hz : z ∈ withinCell g x) : (((z : ZMod N).val):ℤ) = z := by
    rw [withinCell,mem_Ico] at hz
    rw [ZMod.val_intCast,Int.emod_eq_of_lt hz.1 (by omega)]
  intro i hi j hj eq
  simp only [Int.cast_add,add_left_inj] at eq
  exact (v i hi).symm.trans ((congrArg (fun y : ZMod N => (y.val:ℤ)) eq).trans (v j hj))

end Flow

end Energy

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
