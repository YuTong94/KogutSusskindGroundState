import KSVacuum.NeumannCentered
import KSVacuum.NeumannExtension
import KSVacuum.HessianChartPoint

/-!
# Present a localized Hessian on the integration cube as a Neumann potential
-/

noncomputable section
open Filter Topology Metric
open scoped Classical ContDiff NNReal
namespace KSVacuum.Neumann

open Hessian Hessian.Coordinates
variable {I : Type} [Fintype I] [DecidableEq I] {R : ℝ} {f : (I → ℝ) → ℝ}
variable {S α c M V L : ℝ} {k : ℕ} {G : Hessian.Grid I}

/-- Identifies the density, its gradient and the orientation of the Hessian. -/
structure Presents (B : Box I) (P : Potential I) (f : (I → ℝ) → ℝ) : Prop where
  energy : Set.EqOn P.U f B.carrier
  grad : ∀ x ∈ B.carrier, ∀ i, P.A i x = Coordinates.force f x i
  jac : ∀ x ∈ B.carrier, Matrix.of (P.jac x) = matrix f x

theorem present (p : 0 < R) (q : R < S)
    (d : ∀ x ∈ closedBall 0 S, ContDiffAt ℝ 2 f x) :
    ∃ P : Potential I, Presents (centeredBox I p) P f := by
  obtain ⟨g,t,v⟩ := smooth_extension p q d
  have e (x) (a : x ∈ (centeredBox I p).carrier) : g =ᶠ[𝓝 x] f :=
    v x (by rwa [centered_carrier] at a)
  refine ⟨ofSmooth t,fun x a => (e x a).self_of_nhds,?_,?_⟩
  · exact fun x a i => congrFun (force_germ (e x a)) i
  exact fun x a => matrix_germ (e x a)

theorem Presents.regular {P : Potential I} {p : 0 < R}
    (d : Presents (centeredBox I p) P f)
    (w : Well G α c M V S L k f) (q : R ≤ S) :
    Regular (centeredBox I p) P G α c M := by
  intro x hx
  rw [d.jac x hx]
  rw [centered_carrier] at hx
  exact w.family.control x (closedBall_subset_closedBall q hx)

omit [Fintype I] in
theorem Presents.center {P : Potential I} {B : Box I}
    (d : Presents B P f) {x : I → ℝ} (h : x ∈ B.carrier)
    (b : Coordinates.force f x = 0) : Center B P x :=
  ⟨h,fun i => (d.grad x h i).trans (congrFun b i)⟩

end KSVacuum.Neumann
