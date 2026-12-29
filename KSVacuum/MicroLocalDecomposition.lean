import KSVacuum.MicroLocalSummed
import KSVacuum.MicroLocalPhysical
import KSVacuum.MicroLocalSchwarz

/-!
# Finite representations of extensive coefficients on a complex neighborhood
-/

noncomputable section
open Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler.Locality

open scoped Quaternion RealInnerProductSpace
open PW.Micro
variable {N M : ℕ} [NeZero N] [NeZero M]
open Finset Haar
variable {x y : Input N M} {r k l q C : ℝ}
variable {f g : Source N M} {a : SpatialSite N M} {D p : ℝ}
variable {j : ℕ}

structure Decomposition (r k p C : ℝ) (j : ℕ) : Prop where
  pos : 0 ≤ C
  edge : ∀ {N M : ℕ} [NeZero N] [NeZero M] (e : SpatialEdge N M),
    Tame r k p e.1 C (edgeCoeff r j e)
  total : ∀ {N M : ℕ} [NeZero N] [NeZero M] {x : Input N M}, Box r k x →
    coeff r j x = ∑ e, edgeCoeff r j e x

theorem Decomposition.grow (d : Decomposition r k p C j) (u : Level p) (h : C ≤ D) :
    Decomposition r k p D j :=
  ⟨d.pos.trans h,fun e => (d.edge e).enlarge h u.pos.le,d.total⟩

theorem Decomposition.gradient (d : Decomposition r l (faster p) C j)
    (s : Small r) (t : k < l) (h : Level k) (v : Level p)
    (e : SpatialEdge N M) (i : Fin 3) :
    Tame r k p e.1 (chargeSum r k l p C) (angularC e i (coeff r j)) := by
  let F : Source N M := fun x => ∑ m, angularC e i (edgeCoeff r j m) x
  have a (x : Input N M) (b : Box r k x) :
      angularC e i (coeff r j) x = F x := by
    have w : coeff r j =ᶠ[𝓝 x] (fun y => ∑ m, edgeCoeff r j m y) :=
      (b.neighborhood s t).mono fun _ g => d.total g
    rw [angularC,w.fderiv_eq]
    exact source_sum_deriv (fun m => (d.edge m).smooth (b.mono s t.le)) _
  have g : Tame r k p e.1 (chargeSum r k l p C) F :=
    sum_marked (fun m => d.edge m) s t h v e i
  refine ⟨g.nonneg,?_,fun _ b => (congrArg norm (a _ b)).trans_le (g.size b),?_⟩
  · intro x b
    have w : coeff r j =ᶠ[𝓝 x] (fun y => ∑ m, edgeCoeff r j m y) :=
      (b.neighborhood s t).mono fun _ u => d.total u
    exact angularC_smooth ((source_sum_diff
      (fun m => (d.edge m).smooth (b.mono s t.le))).congr_of_eventuallyEq w) e i
  intro x y n b c u
  rw [a x b,a y c]
  exact g.osc b c u

end KSVacuum.Physical.MicroEuler.Locality
