import KSVacuum.VarianceSymmetryRepeated
import KSVacuum.VarianceSymmetryDeckForce
import KSVacuum.CoverKernelDeckEnergy
import KSVacuum.RectBulkSmooth

/-!
# The complete classical gradient intertwines with replication
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

variable {k N M T n m l N' M' T' n' m' l' : ℕ}
variable {P : Mesh k N M T n m l} {Q : Mesh k N' M' T' n' m' l'}

namespace ParentTiling
variable (p : ParentTiling n m l n' m' l') {V : Edge n m l → GroupQ} {δ : ℝ}

theorem curvature (a : Curvature V δ) : Curvature (V ∘ p.edge) δ := by
  refine ⟨a.nonneg,fun x i j => ?_⟩
  simp only [Function.comp_apply,edge,p.vertex_add,p.vertex_step]
  exact a.face _ _ _

include p in
theorem fits [NeZero n'] [NeZero m'] [NeZero l'] {R : ℕ}
    (a : FitsWindow n m l R) : FitsWindow n' m' l' R :=
  ⟨a.1.trans_le (Nat.le_of_dvd (NeZero.pos _) p.east),
    a.2.1.trans_le (Nat.le_of_dvd (NeZero.pos _) p.north),
    a.2.2.trans_le (Nat.le_of_dvd (NeZero.pos _) p.time)⟩

end ParentTiling


namespace MeshTiling
variable (h : MeshTiling P Q)

variable [NeZero N] [NeZero M] [NeZero T] [NeZero n] [NeZero m] [NeZero l]
variable [NeZero N'] [NeZero M'] [NeZero T'] [NeZero n'] [NeZero m'] [NeZero l']

open Atlas TreeChart TreeChart.Series
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow
variable {d X Y : ℕ} {g f : Uneven.AxisMap d} {c B β γ α J A δ σ : ℝ}
    {D : Responses g f c} {G : Entries}
    (w : Window k) (V : Edge n m l → GroupQ)

variable (q₁ : g.Repeats N X) (q₂ : f.Repeats M Y)
    (grid : CompleteGrid g f c B β) (hc : 0 < c) (g₀ : RepeatingClassical N M T G)
variable (s₀ : Series.Admissible G α A) (p : 0 < α) (lγ : 0 < γ)
    (cells : Assignment D γ J (8192*B))
open Hessian Hessian.Cover
include q₁ q₂ grid hc g₀ s₀ p lγ cells

theorem classical_force (b : Curvature V w.parent) (σ : ℝ)
    (x : P.Scalar → ℝ) (e : x ∈ closedBall 0 (freeRadius w α A γ J B)) :
    Coordinates.force (Q.classical w D G σ (V ∘ h.parent.edge)) (x ∘ h.scalar) =
      Coordinates.force (P.classical w D G σ V) x ∘ h.scalar := by
  have u := P.window_coords w x α A γ J B e
  have v := Q.window_coords w (x ∘ h.scalar) α A γ J B (copy_closed h.scalar e)
  have a := (P.classical_smooth s₀ p cells lγ w b u σ 1).differentiableAt (by norm_num)
  have d := (Q.classical_smooth s₀ p cells lγ w (h.parent.curvature b) v σ 1).differentiableAt (by norm_num)
  exact h.copy_force a d (h.deck_energy w V q₁ q₂ grid hc g₀ σ) (h.classical w V q₁ q₂ grid hc g₀ σ)

end MeshTiling

end KSVacuum.Haar.Forest.Rect.Mesh
