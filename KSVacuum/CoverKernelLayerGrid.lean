import KSVacuum.WeakSymbolGeometry

/-!
# Clock-independent transition data and the physical time meshes
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh.RunPlan

open Uneven.Slab Uneven.Slab.Elliptic Exhaustion Energy.Flow
variable {c B β : ℝ} {X N q l m n j i : ℕ}

/-- The clock-independent data of one square response grid. -/
structure Sheet (c : ℝ) where
  width : ℕ
  axis : Uneven.AxisMap width
  form : Responses axis axis c

/-- The exact two spatial partitions determine the same transition
on any straight time interval of matching pitch. -/
def Across (N q d X : ℕ) [NeZero X] (U V : Sheet c) (B β : ℝ) : Prop :=
  ∃ (_ : NeZero N) (_ : NeZero q) (T t : ℕ) (P : Mesh d N N T q q t)
    (p : KSVacuum.Grid N q) (w : p.pitch = d) (e : 2 ∣ q) (b : 100 ≤ d),
      P.east = ofGrid p w e b ∧ P.north = ofGrid p w e b ∧
      P.GridStep U.axis U.axis V.axis V.axis X X c B β

namespace FreeStep
variable (s : FreeStep) (e : 2 ∣ s.parent) {k : ℕ} (hk : 0 < k)
  [NeZero s.child] [NeZero s.parent] [NeZero X] {U V : Sheet c}

theorem grid_transition (a : Across s.child s.parent s.pitch X U V B β) :
    (s.geometry e hk).GridStep U.axis U.axis V.axis V.axis X X c B β := by
  obtain ⟨_,_,T,t,P,p,w,u,b,f,g,v⟩ := a
  have x : (s.geometry e hk).east = P.east := f.symm
  have y : (s.geometry e hk).north = P.north := g.symm
  have i := v.input
  have h := i.grids
  have r : (s.geometry e hk).Successor U.axis U.axis X X c B β := by
    refine ⟨?_,?_,s.time_knots e hk,rfl,h.child,?_,h.tiling⟩
    · rw [x]; exact h.east
    · rw [y]; exact h.north
    rw [x,y]
    exact h.parent
  refine ⟨⟨r,i.cover,i.test,i.aspect,i.scale_bound,i.rate⟩,v.quotient,v.cover,v.test,?_,?_⟩
  · rw [x]; exact v.east
  rw [y]; exact v.north

end FreeStep

end KSVacuum.Haar.Forest.Rect.Mesh.RunPlan
