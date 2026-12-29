import KSVacuum.MicroTransportLift

/-!
# Differentiation of the input curve with quadratic rescaling of all weights
-/

noncomputable section
open Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler

open scoped Quaternion RealInnerProductSpace
open PW.Micro
variable {N M : ℕ} [NeZero N] [NeZero M]
variable {r : ℝ} {x : Input N M}

theorem square_curve {G : Type} [NormedAddCommGroup G] [NormedSpace ℂ G]
    [NormedSpace ℝ G] [IsScalarTower ℝ ℂ G] (v : G) (t : ℝ) :
    HasDerivAt (fun z : ℝ => ((z:ℂ)^2) • v) ((2*(t:ℂ)) • v) t := by
  have d := (hasDerivAt_id' t).ofReal_comp
  have u := (d.mul d).smul_const v
  simpa only [Pi.mul_apply,one_mul,mul_one,Complex.ofReal_one,sq,two_mul] using u

theorem track_rate (u : Small r) (h : x ∈ admissibleSet N M r) :
    Rate (track r x) (trackSpeed r x) := by
  intro t
  have d := (orbit_solves u h).path t
  have f := (square_curve x.2.2 t).hasDerivWithinAt (s := (I : Set ℝ))
  have p := (hasDerivAt_const (t:ℝ) x.1).hasDerivWithinAt (s := (I : Set ℝ))
  rw [trackSpeed_apply]
  refine (p.prodMk (d.prodMk f)).congr_of_mem ?_ t.2
  intro a ha
  simp only [extend,Set.projIcc_of_mem zero_le_one ha,track_apply]

end KSVacuum.Physical.MicroEuler
