import KSVacuum.CoverKernelLattice
import KSVacuum.RectHessianGrid

/-!
# Actual free-link and colour coordinates on the rectangular lattice cover
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Hessian.Cover

open Sheets KSVacuum.Haar.Forest.Rect
open scoped MatrixOrder

variable {k n m l N M T : ℕ}
variable (P : Mesh k N M T n m l)
variable [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]
variable {α c C : ℝ} {A : Lift P.Scalar → Lift P.Scalar → ℝ}

theorem mesh_growth (s : Finset (Lift P.Scalar)) :
    (localGrid (grid P.location) s).Growth (Mesh.multiplicity k * 8) 3 :=
  Sheets.growth P.location P.code P.location_injective s

theorem mesh_rows (a : Rows (grid P.location) α C A) :
    P.scalarGrid.Rows α C ((quotient P.Scalar).matrix A) :=
  (contracts P.location).rows a

theorem mesh_coercive (r : 0 < α) (g : 0 < c) (a : Rows (grid P.location) α C A)
    (s : ∀ x y, A x y = A y x) (t : ∀ u, Cube.Matrix.Lower (restrict A u) c) :
    Coercive (grid P.location) α c C (Mesh.multiplicity k * 8) 3 A := by
  refine ⟨r,g,by positivity,mesh_growth P,a,?_,t⟩
  rw [show (fun x y => A y x) = A by funext x y; exact s y x]
  exact a

theorem mesh_logarithm (r : 0 < α) (g : 0 < c) (a : Rows (grid P.location) α C A)
    (j : Invariant A) (s : ∀ x y, A x y = A y x)
    (t : ∀ u, Cube.Matrix.Lower (restrict A u) c) :
    let Q := quotient P.Scalar
    let K := (C+1) * bill (Mesh.multiplicity k * 8) α c C 3
    (Q.matrix A).PosDef ∧ ∃ L, Rows (grid P.location) (decay α c C/2) K L ∧
      Q.matrix L = cfc log (Q.matrix A) ∧
      |log (Q.matrix A).det - Q.fundamental L| ≤ Fintype.card P.Scalar *
        (exp (-(decay α c C/2)*(shortest n m l:ℝ))*K) := by
  have h := mesh_coercive P r g a s t
  have v := Sheets.positive h j s
  obtain ⟨L,b,u⟩ := h.logarithm_exists
  obtain ⟨w,e⟩ := u P.Scalar (quotient _) j.joint.compatible v
  exact ⟨v,L,b,w,e _ (separated P.location)⟩

theorem mesh_roots (r : 0 < α) (g : 0 < c) (a : Rows (grid P.location) α C A)
    (j : Invariant A) (s : ∀ x y, A x y = A y x)
    (t : ∀ u, Cube.Matrix.Lower (restrict A u) c) :
    let Q := quotient P.Scalar
    let K := inverseMass (bill (Mesh.multiplicity k * 8) α c C 3)
    ∃ R S, Rows (grid P.location) (decay α c C/2) K R ∧
      Rows (grid P.location) (decay α c C/2) (C*K) S ∧
      Q.matrix R = (CFC.sqrt (Q.matrix A))⁻¹ ∧ Q.matrix S = CFC.sqrt (Q.matrix A) := by
  have h := mesh_coercive P r g a s t
  obtain ⟨R,S,b,d,u⟩ := h.roots_exist
  exact ⟨R,S,b,d,u P.Scalar (quotient _) j.joint.compatible (Sheets.positive h j s)⟩

end KSVacuum.Hessian.Cover
