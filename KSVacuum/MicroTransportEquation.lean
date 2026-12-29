import KSVacuum.MicroTransportSmooth
import KSVacuum.MicroTransportComposition

/-!
# Differentiation at the final time of a characteristic integral
-/

noncomputable section
open Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler

open scoped Quaternion RealInnerProductSpace
open PW.Micro
variable {N M : ℕ} [NeZero N] [NeZero M]
variable {r : ℝ} {x : Input N M}

def transportOp (r : ℝ) (j : ℕ) (f : Source N M) (x : Input N M) :=
  fderiv ℂ f x (trackSpeed r x 1) + (j:ℝ) • f x

variable {f : Source N M} (k : Characteristic r x) (v : ContDiffAt ℂ ∞ f x)
include k v

theorem Characteristic.derivative :
    HasDerivWithinAt (fun t => f (extend (track r x) t))
      (fderiv ℂ f x (trackSpeed r x 1)) I (1:ℝ) := by
  have d := track_rate k.small k.domain 1
  have q : HasFDerivAt f ((fderiv ℂ f x).restrictScalars ℝ) (extend (track r x) (1:ℝ)) := by
    rw [show (1:ℝ) = ((1:I):ℝ) from rfl,extend_val,track_finish k.small k.domain]
    exact (v.differentiableAt (by simp)).hasFDerivAt.restrictScalars ℝ
  exact q.comp_hasDerivWithinAt _ d

theorem Characteristic.weighted_derivative (j : ℕ) :
    HasDerivWithinAt (fun t : ℝ => t^j • f (extend (track r x) t))
      (transportOp r j f x) I (1:ℝ) := by
  have d : HasDerivWithinAt (fun t : ℝ => t^j) (j:ℝ) I (1:ℝ) := by
    simpa using (hasDerivAt_pow j (1:ℝ)).hasDerivWithinAt (s := (I : Set ℝ))
  have e : extend (track r x) (1:ℝ) = x :=
    (extend_val (track r x) 1).trans (track_finish k.small k.domain)
  have w := d.smul (k.derivative v)
  simp only [one_pow,one_smul,e] at w
  exact w

theorem Characteristic.equation (j : ℕ) {p : C(I,ℂ)}
    (b : ∀ a : I, (a:ℝ)^j • f (track r x a) = primitive p a) :
    transportOp r j f x = p 1 := by
  have d := k.weighted_derivative v j
  have y : HasDerivWithinAt (accum p) (transportOp r j f x) I (1:ℝ) := by
    refine d.congr_of_mem ?_ (show (1:ℝ) ∈ I from ⟨zero_le_one,le_rfl⟩)
    intro t ht
    let z : I := ⟨t,ht⟩
    change accum p z = (z:ℝ)^j • f (extend (track r x) z)
    rw [extend_val,b]
    rfl
  have l := (accum_deriv p (1:I)).hasDerivWithinAt (s := (I : Set ℝ))
  rw [extend_val] at l
  exact UniqueDiffWithinAt.eq_deriv I (uniqueDiffOn_Icc zero_lt_one 1 (1:I).2) y l

end KSVacuum.Physical.MicroEuler
