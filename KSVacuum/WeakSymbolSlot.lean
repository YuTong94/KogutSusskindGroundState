import KSVacuum.WeakSymbolTiling
import KSVacuum.CoverKernelLayerStack

/-!
# The numbered paired-cell kernel of a scheduled block
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh.RunPlan

open Uneven.Slab.Elliptic Exhaustion Energy.Flow
open Weak.Gaussian.Cells CircleLog CircleLog.Probe TreeChart
namespace FreeStep
variable (s : FreeStep) [NeZero s.parent] [NeZero s.child] [NeZero s.pitch]
  (P : Mesh s.pitch s.child s.child (2*s.pitch) s.parent s.parent 2)

theorem paired_card : Fintype.card P.Residual = s.size := by
  rw [P.residual_count,size]
  simp only [Vert,Fintype.card_prod,ZMod.card,Nat.mul_sub]
  congr 1 <;> ring

def numbering : P.Residual ≃ Fin s.size := Fintype.equivFinOfCardEq (s.paired_card P)

variable {k X L : ℕ} {g : Uneven.AxisMap k} {c γ C A R B β : ℝ}
  (D : Responses g g c) (U : Index → P.Residual × ℤ → ℝ)

/-- The same real Hessian is used at full and half insertion strength. -/
def symbolKernel : Kernel (Fin s.size) :=
  kernel D (@root s.child s.child (2*s.pitch)) (numbered (s.numbering P) U)

theorem symbol_bound (p : g.Repeats s.child X) (u : CompleteGrid g g c B β)
    (hc : 0 < c) (b : 0 < γ) (hB : 0 < B) (h : s.pitch ≤ L)
    (a : Assignment D γ C (8192*B))
    (v : Stencil (@root s.child s.child (2*s.pitch)) U A R)
    (t : Tests s.pitch s.child s.child (2*s.pitch) U) :
    Fiber (Weak.Gaussian.Cells.rate γ) (price γ C A R) (floorBound L B)
      (max (floorBound L B) (price γ C A R)) (complexKernel (s.symbolKernel P D U)) :=
  realized_fiber p p u hc hB a b (numbered_stencil (s.numbering P) v)
    (t.number (s.numbering P)) (floorBound_pos L hB) (floorBound_le h B)

end FreeStep

end KSVacuum.Haar.Forest.Rect.Mesh.RunPlan
