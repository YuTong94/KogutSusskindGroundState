import KSVacuum.MicroTransportPDE
import KSVacuum.MicroBarrierPhysical

/-!
# Smoothness up to zero time for the desingularized coefficients
-/

noncomputable section
open Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler

open scoped Quaternion RealInnerProductSpace
open PW.Micro
variable {N M : ℕ} [NeZero N] [NeZero M]
open MeasureTheory Finset
open Haar

variable {X Y : State N M} {s r : ℝ}
variable {x : Input N M} {f g : Source N M}
open Barrier

def ambientProfile (j : ℕ) (f : Source N M) (X : State N M)
    (z : Point (SpatialEdge N M)) :=
  z.1^j * (f (physicalInput (actual X) z.2 (uniform N M (z.1^2)))).re

theorem RealSource.ambient (q : RealSource r f) (h : Tube r s X Y) (j : ℕ) :
    ContDiffAt ℝ ∞ (ambientProfile j f X) (s,actual Y) := by
  have d : ContDiffAt ℝ ∞ (fun z : Point (SpatialEdge N M) => (z.2,z.1^2)) (s,actual Y) :=
    contDiffAt_snd.prodMk (contDiffAt_fst.pow 2)
  have a := ((physicalInput_smooth (actual X)).of_le (by simp : (∞:ℕ∞ω) ≤ ω)).contDiffAt.comp
    (s,actual Y) d
  have b := ((q h).1.restrict_scalars ℝ).comp (s,actual Y) a
  exact (contDiffAt_fst.pow j).mul (Complex.reCLM.contDiff.contDiffAt.comp (s,actual Y) b)

theorem profiles_smooth {l c : ℝ} {D : Set (State N M)}
    (h : ∀ s ∈ Set.Icc l c, ∀ Y ∈ D, Tube r s X Y) (j : ℕ) :
    Smooth l c D (profiles r X j) :=
  Smooth.ambient (ambientProfile j (coeff r j) X)
    fun _ a _ b => (coeff_real r j).ambient (h _ a _ b) j

theorem profiles_origin (u : Short r) (X : State N M) (j : ℕ) : profiles r X j 0 X = 0 := by
  cases j with
  | zero => simp [profiles,profile,coeff_start u]
  | succ j => simp [profiles,profile]

end KSVacuum.Physical.MicroEuler
