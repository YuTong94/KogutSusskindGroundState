import KSVacuum.MicroTransportSmooth
import KSVacuum.MicroTransportComposition

/-!
# Integrals along prefixes are true primitives, including the singular transport source
-/

noncomputable section
open Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler

open scoped Quaternion RealInnerProductSpace
open PW.Micro
variable {N M : ℕ} [NeZero N] [NeZero M]
variable {r : ℝ} {x : Input N M}

theorem pathSum_congr {p q : C(I,ℂ)} (h : ∀ a : I, 0 < (a:ℝ) → p a = q a) :
    pathSum p = pathSum q := by
  rw [pathSum_eq,pathSum_eq]
  apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
  intro z hz
  let a : I := ⟨z,hz.1.le,hz.2.le⟩
  change extend p a = extend q a
  rw [extend_val,extend_val]
  exact h a hz.1

theorem pathSum_smul (c : ℝ) (p : C(I,ℂ)) : pathSum (c • p) = c • pathSum p :=
  (pathSum.restrictScalars ℝ).map_smul c p

variable {f : Source N M} (k : Characteristic r x) (d : ∀ t, ContDiffAt ℂ ∞ f (track r x t))
include k d

theorem Characteristic.source (a b : I) :
    ContDiffAt ℂ ∞ f (track r (track r x a) b) := by
  rw [k.compose]
  exact d _

theorem Characteristic.scaled_regularized (a b : I) (hb : 0 < (b:ℝ)) :
    regularized r f (track r x a) b = (a:ℝ) • regularized r f x (a*b) := by
  apply smul_right_injective ℂ (show (b:ℝ) ≠ 0 from hb.ne')
  change (b:ℝ) • regularized r f (track r x a) b =
    (b:ℝ) • (a:ℝ) • regularized r f x (a*b)
  rw [regularized_identity k.small (k.along a) (k.source d a),k.compose,
    smul_smul,mul_comm (b:ℝ) (a:ℝ)]
  have e := regularized_identity k.small k.domain d (a*b)
  exact e.symm

theorem Characteristic.first_primitive (a : I) :
    initialCoeff r f (track r x a) = primitive (regularized r f x) a := by
  rw [initialCoeff,← hardyL_identity,hardyL_apply,← pathSum_smul]
  apply pathSum_congr
  intro b hb
  rw [_root_.smul_apply,segment_apply]
  exact k.scaled_regularized d a b hb

theorem Characteristic.next_integral (j : ℕ) (a : I) :
    timesL (clockPow j) (transported r f (track r x a)) =
      timesL (clockPow j) (MicroEuler.segment a (transported r f x)) := by
  apply ContinuousMap.ext
  intro b
  rw [timesL_apply,timesL_apply,segment_apply,transported_apply (k.source d a),
    transported_apply d,k.compose]

theorem Characteristic.next_primitive (j : ℕ) (a : I) :
    (a:ℝ)^(j+1) • nextCoeff r j f (track r x a) =
      primitive (timesL (clockPow j) (transported r f x)) a := by
  rw [nextCoeff,k.next_integral d,← hardyL_identity,hardyL_apply,← pathSum_smul,← pathSum_smul]
  apply pathSum_congr
  intro b _
  rw [_root_.smul_apply,_root_.smul_apply,segment_apply,timesL_apply,timesL_apply,segment_apply]
  change (a:ℝ)^(j+1) • (((b:ℝ):ℂ)^j • _) =
    (a:ℝ) • (((((a:ℝ)*(b:ℝ)):ℝ):ℂ)^j • _)
  rw [← Complex.coe_smul,← Complex.coe_smul,smul_smul,smul_smul,
    Complex.ofReal_pow,Complex.ofReal_mul,pow_succ,mul_pow]
  congr 1
  ring

end KSVacuum.Physical.MicroEuler
