import KSVacuum.RectTreeQuadratic

/-!
# The classical two-tensor contribution along the reconstructed free variation
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.TreeChart

open Atlas Linearized Multiplicative
variable {k n m l r N M T : ℕ}
  (x : Vert N M T) (z : Fin 3 → ℤ) (i : Fin 3)
  {U : ℝ → Edge N M T → GroupQ} {A : Edge N M T → ℍ}
  (h : Tangent U A)
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow
open Energy (Lattice)
variable (v u : Energy.Lattice) (e : Index) (a : Fin 3)
variable [NeZero N] [NeZero M] [NeZero T]
variable {g f : Uneven.AxisMap k} {c γ J K B δ : ℝ} {D : Responses g f c}
open Mesh

def root (x : Vert N M T) : Energy.Lattice := (x.2.2.val,x.1.val,x.2.1.val)

theorem root_projects : project N M T (root x) = x := by simp [project,root]

def classicalPart (D : Responses g f c) (U : Edge N M T → GroupQ) :=
  ∑ a, ∑ x : Vert N M T, D.value (root x) (datum (root x) U a)

def leading (D : Responses g f c) (A : Edge N M T → ℍ) :=
  ∑ a, ∑ x : Vert N M T, D.value (root x) (lifted A a)

include h in
theorem classical_limit (s : Assignment D γ J K) (p : 0 < γ) :
    Tendsto (fun t : ℝ => t⁻¹^2 * classicalPart D (U t)) (𝓝[≠] 0) (𝓝 (leading D A)) := by
  simp only [classicalPart,leading,Finset.mul_sum]
  exact tendsto_finsetSum _ fun a _ =>
    tendsto_finsetSum _ fun x _ => quadratic h (root x) a s p

variable [NeZero n] [NeZero m] [NeZero l] (P : Mesh k N M T n m l)
  (w : Window k) (Y : P.Residual → Color)

theorem free_limit {d : ℕ} {g f : Uneven.AxisMap d} {D : Responses g f c}
    (s : Assignment D γ J K) (p : 0 < γ) :
    Tendsto (fun t : ℝ => t⁻¹^2 * classicalPart D (P.fields w 1 (t • Y))) (𝓝[≠] 0)
      (𝓝 (leading D (Linearized.velocity P w Y))) :=
  classical_limit (curve_tangent P w Y) s p

end KSVacuum.Haar.Forest.Rect.TreeChart
