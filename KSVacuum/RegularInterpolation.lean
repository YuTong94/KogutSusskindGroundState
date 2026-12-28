import KSVacuum.RegularPartition
import KSVacuum.BoundedExtension
import KSVacuum.PerturbedInterpolation

/-!
# The normalized interpolation formula and its extensive error on all admissible sets
-/

noncomputable section
open Finset Real MeasureTheory Metric
namespace KSVacuum.Hessian
open Cube.Matrix Matrix Perturbed
open scoped MatrixOrder NNReal

variable {I J : Type} [Fintype I] [Fintype J]
variable {α C c η M a b L U V B : ℝ} {k : ℕ}
variable {G : Grid I} {R z : ℝ}
  {Q : (I → ℝ) → Mat I} {E : (I → ℝ) → ℝ} {F : (I → ℝ) → (I → ℝ)}
  {A W : (I → ℝ) → ℝ} {S : Set (I → ℝ)}
variable [DecidableEq I] {u : I → ℝ}

def expansion (E A W : (I → ℝ) → ℝ) (S : Set (I → ℝ)) (a z : ℝ) :=
  let U := ∫ x in S, exp (-E x/z - A x)
  let estimate := E 0/z - log ((√(2*π*z))^Fintype.card I) +
    ∫ t in (0:ℝ)..1, Perturbed.average z W t
  0 < U ∧ 0 ≤ -log U - estimate ∧
    -log U - estimate ≤ 4*Fintype.card I*Scales.tail (a^2/4) z

omit [DecidableEq I] in
theorem accurate.expand (p : accurate E A W S a z) (hz : 0 < z)
    (c : Continuous W) (d : ∃ D, ∀ x, |W x| ≤ D) :
    expansion E A W S a z := by
  obtain ⟨q,l⟩ := d
  obtain ⟨o,_,v,j⟩ := p
  refine ⟨o,?_⟩
  have t := Perturbed.interpolate c l hz
  constructor <;> linarith

theorem Family.extension (h : Family G α c M V k R L Q)
    (f : Extends Q R A W) (l : Perturbed.Variation (chart Q '' closedBall 0 R) B W) :
    ∃ Y, Potential B Y ∧ (∃ D, ∀ x, |Y x| ≤ D) ∧ Extends Q R A Y := by
  have m := (isCompact_closedBall _ _).image_of_continuousOn h.chart_lipschitz.continuousOn
  have n := (Set.nonempty_of_mem (mem_closedBall_self (x:=(0 : I → ℝ)) h.radius)).image (chart Q)
  obtain ⟨Y,y,d,p⟩ := l.extension m n
  refine ⟨Y,y,d,?_⟩
  filter_upwards [f,ae_restrict_of_forall_mem m.measurableSet (fun _ hw => p hw)] with x hx hy
  exact hy.trans hx

end KSVacuum.Hessian
