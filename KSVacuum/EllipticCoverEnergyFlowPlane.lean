import KSVacuum.EllipticCoverEnergyFlowQuotient
import KSVacuum.EllipticPeriodicAction

/-!
# Observation of the rectangular flow on a single time plane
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
variable {T M : ℕ} [NeZero N] [NeZero M] [NeZero L] [NeZero T]
  (h : N ∣ L) (q : M ∣ L) (τ : ℤ) (k : ℕ) {c : ℝ}
  (X : VectorField (Rect T N M) 2)

abbrev TripleField (L : ℕ) := Fin 3 → Nodes L

def view (h : N ∣ L) (q : M ∣ L) (τ : ℤ) : Signal (Rect T N M) 2 →L[ℂ] Nodes L :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Site L => ℂ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun z => lp.evalCLM ℂ (fun _ : Rect T N M => ℂ) 2 (τ,projection h q z))

def observe (h : N ∣ L) (q : M ∣ L) (τ : ℤ) :
    VectorField (Rect T N M) 2 →L[ℝ] TripleField L :=
  (ContinuousLinearMap.pi fun i => (view h q τ).comp (axis i)).restrictScalars ℝ

omit [NeZero N] [NeZero M] [NeZero T] [NeZero L] in
theorem view_slice (u : Signal (Rect T N M) 2) :
    Walk.periodic (view h q τ u) = slice (Energy.quotient T N M) u τ := by
  funext x y
  change u (τ,projection h q (x,y)) = _
  rw [project_int]
  rfl

omit [NeZero N] [NeZero M] in
theorem track_repeat (c : ℝ) :
    inflate (Energy.quotient T N M) X = Exhaustion.extend (track h q k c X) := by
  rw [← inflate_lift h q,← repeated]
  rfl

def planeField (k : ℕ) (c : ℝ) (V : TripleField L) : TripleField L :=
  ![((c^2:ℝ):ℂ) • rotate k 0 L (V 2),
    ((c^2:ℝ):ℂ) • rotate k 1 L (V 2),
    difference k 0 L (V 1) - difference k 1 L (V 0)]

def planeMap (k : ℕ) (c : ℝ) : TripleField L →L[ℝ] TripleField L :=
  let A : TripleField L →ₗ[ℂ] TripleField L := {
    toFun := planeField k c
    map_add' := by
      intro U V
      funext i
      fin_cases i <;> simp [planeField,smul_add]
      abel
    map_smul' := by
      intro z U
      funext i
      fin_cases i <;> simp [planeField,smul_sub,smul_comm z]
  }
  A.toContinuousLinearMap.restrictScalars ℝ

end Flow

end Energy

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
