import KSVacuum.RectBlockPotential
import KSVacuum.RectBlockExponential
import KSVacuum.RootedJetReadSlot
import KSVacuum.VarianceRootDeckTransport

/-!
# Copying a linear tree reading to any larger period
-/

noncomputable section
open Filter Topology MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace ENNReal
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas TreeChart TreeChart.Series Linearized Real Finset
open Uneven.Slab.Elliptic.Exhaustion hiding origin project
open Energy.Flow
variable {N M T N' M' T' n m l n' m' l' k : ℕ}
  {P : Mesh k N M T n m l} {Q : Mesh k N' M' T' n' m' l'}
  [NeZero N] [NeZero M] [NeZero T] [NeZero N'] [NeZero M'] [NeZero T']
  [NeZero n] [NeZero m] [NeZero l] [NeZero n'] [NeZero m'] [NeZero l']
  {L : (Edge n m l → Color) →ₗ[ℝ] (Edge N M T → ℍ)}
  {L' : (Edge n' m' l' → Color) →ₗ[ℝ] (Edge N' M' T' → ℍ)}
  (h : ParentTiling N M T N' M' T') (u : ParentTiling n m l n' m' l')

omit [NeZero N] [NeZero M] [NeZero T] [NeZero N'] [NeZero M'] [NeZero T'] in
theorem ParentTiling.tangent {V : ℝ → Edge N M T → GroupQ} {A : Edge N M T → ℍ}
    (p : Tangent V A) :
    Tangent (fun t => V t ∘ h.edge) (A ∘ h.edge) := by
  refine ⟨?_,fun e => p.rate (h.edge e)⟩
  rw [p.at_zero]
  rfl

omit [NeZero N] [NeZero M] [NeZero T] [NeZero N'] [NeZero M'] [NeZero T'] in
theorem ParentTiling.reading (x : Energy.Lattice) (i : Series.Slot) (A : Edge N M T → ℍ)
    (s : Linearized.Skew A) :
    readSlot N' M' T' x i (A ∘ h.edge) = readSlot N M T x i A := by
  have p := exponential_tangent (colourField A)
  rw [imaginary_colourField A s] at p
  let z := displace x (Energy.Flow.origin i.1)
  have a := chi_deriv (project N' M' T' x) z i.1.2.1 (h.tangent p) i.2
  have b := chi_deriv (project N M T x) z i.1.2.1 p i.2
  apply a.unique
  apply b.congr_of_eventuallyEq
  refine Eventually.of_forall fun t => ?_
  change chi _ z i.1.2.1 (exponential (colourField A) t ∘ mapLinks h.vertex) i.2 = _
  rw [h.moves.angle,h.vertex_project]

def CopiesLift (h : ParentTiling N M T N' M' T') (u : ParentTiling n m l n' m' l')
    (L : (Edge n m l → Color) →ₗ[ℝ] (Edge N M T → ℍ))
    (L' : (Edge n' m' l' → Color) →ₗ[ℝ] (Edge N' M' T' → ℍ)) : Prop :=
  ∀ Z, L' (u.angles Z) = L Z ∘ h.edge

end KSVacuum.Haar.Forest.Rect.Mesh
