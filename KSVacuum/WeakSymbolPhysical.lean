import KSVacuum.WeakSymbolGeometry
import KSVacuum.WeakGaussianPeriodic

/-!
# Uniform Fourier bounds for the physical forest Hessian
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh.RunPlan

open Uneven.Slab.Elliptic Exhaustion Energy.Flow
open Weak.Gaussian.Cells CircleLog CircleLog.Probe TreeChart

namespace FreeStep
variable (s : FreeStep) (e : 2 ∣ s.parent)
  [NeZero s.child] [NeZero s.parent] [NeZero s.pitch] [NeZero (s.parentClock 1)]

theorem physical_tests (big : 8 < s.cells) :
    Tests s.pitch s.child s.child (2*s.pitch) (s.stencil e) := by
  refine tiling_tests (s.pair_tiles e one_pos) s.short_pairs s.period (window s.pitch_pos) ?_
  intro u _ hu eq z j a
  funext p
  exact Weak.Gaussian.Cells.periodic (s.pair_tiles e one_pos) s.short_pairs s.period
    (s.time_knots e one_pos) (window s.pitch_pos) big rfl
    ((s.pair_tiles e one_pos).trans ((s.geometry e one_pos).time_tiling u))
    ((s.geometry e one_pos).time_tiling u) eq hu (s.time_knots e one_pos) z j a p

def slotBudget (L : ℕ) :=
  (range (L+1)).sup' (nonempty_range_iff.mpr (Nat.succ_ne_zero L))
    (fun d => stencilPrice (window (Nat.succ_pos d)))

omit [NeZero s.child] [NeZero s.parent] [NeZero s.pitch] [NeZero (s.parentClock 1)] in
theorem slotBudget_le {L : ℕ} (h : s.pitch ≤ L) :
    stencilPrice (window s.pitch_pos) ≤ slotBudget L := by
  have v : ∀ (d : ℕ) (p : 0 < d), d ≤ L → stencilPrice (window p) ≤ slotBudget L := by
    rintro (_|d) p t
    · omega
    exact le_sup' (fun i => stencilPrice (window (Nat.succ_pos i))) (mem_range.mpr (by omega))
  exact v _ _ h

theorem uniform_stencil {L : ℕ} (h : s.pitch ≤ L) (big : 8 < s.cells) :
    Stencil (@root s.child s.child (2*s.pitch)) (s.stencil e) (slotBudget L) 5 := by
  have a := s.physical_stencil e big
  have b := s.slotBudget_le h
  exact ⟨a.nonneg.trans b,fun p => (a.rows p).cost b,
    fun p i => (a.columns p i).cost b,a.time⟩

variable {k X L : ℕ} {g : Uneven.AxisMap k} {c γ C B β : ℝ} (D : Responses g g c)

def physicalKernel : Kernel (Fin s.size) := s.symbolKernel (s.pairMesh e) D (s.stencil e)

/-- Both constants are independent of the physical grid size, the length
of the time circle and the index of this block in the run. -/
theorem physical_fiber (p : g.Repeats s.child X) (u : CompleteGrid g g c B β)
    (hc : 0 < c) (b : 0 < γ) (hB : 0 < B) (h : s.pitch ≤ L)
    (a : Assignment D γ C (8192*B)) (big : 8 < s.cells) :
    Fiber (Weak.Gaussian.Cells.rate γ) (price γ C (slotBudget L) 5) (floorBound L B)
      (max (floorBound L B) (price γ C (slotBudget L) 5))
      (complexKernel (s.physicalKernel e D)) :=
  s.symbol_bound (s.pairMesh e) D (s.stencil e) p u hc b hB h a
    (s.uniform_stencil e h big) (s.physical_tests e big)

end FreeStep

end KSVacuum.Haar.Forest.Rect.Mesh.RunPlan
