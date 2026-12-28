import KSVacuum.QuaternionHaar
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The squared first radius and the two orthogonal mixing directions
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Quaternion unitInterval
namespace KSVacuum.Quadrature.Hopf
open Haar

set_option maxRecDepth 8000

def a (q : GroupQ) := (reprQ q).re
def b (q : GroupQ) := (reprQ q).imI
def c (q : GroupQ) := (reprQ q).imJ
def d (q : GroupQ) := (reprQ q).imK

@[fun_prop] theorem continuous_a : Continuous a :=
  Quaternion.continuous_re.comp continuous_subtypeVal
@[fun_prop] theorem continuous_b : Continuous b :=
  Quaternion.continuous_imI.comp continuous_subtypeVal
@[fun_prop] theorem continuous_c : Continuous c :=
  Quaternion.continuous_imJ.comp continuous_subtypeVal
@[fun_prop] theorem continuous_d : Continuous d :=
  Quaternion.continuous_imK.comp continuous_subtypeVal

theorem norm_components (q : ℍ) :
    ‖q‖^2 = q.re^2 + q.imI^2 + q.imJ^2 + q.imK^2 := by
  rw [sq,← Quaternion.normSq_eq_norm_mul_self,Quaternion.normSq_def']

theorem sum_sq (q : GroupQ) : a q^2 + b q^2 + c q^2 + d q^2 = 1 := by
  unfold a b c d
  rw [← norm_components,repr_unit,one_pow]

def t (q : GroupQ) := a q^2 + b q^2

@[fun_prop] theorem continuous_t : Continuous t := by unfold t; fun_prop

theorem second (q : GroupQ) : 1-t q = c q^2 + d q^2 := by
  unfold t
  linarith only [sum_sq q]

theorem t_mem (q : GroupQ) : t q ∈ I := by
  refine ⟨by unfold t; positivity,sub_nonneg.mp ?_⟩
  rw [second]
  positivity

def radius (q : GroupQ) : I := ⟨t q,t_mem q⟩
@[fun_prop] theorem continuous_radius : Continuous radius := continuous_t.subtype_mk _

def cross (i : Bool) (q : GroupQ) :=
  if i then -a q*d q-b q*c q else -a q*c q+b q*d q

@[fun_prop] theorem continuous_cross (i : Bool) : Continuous (cross i) := by
  unfold cross
  cases i <;> simp only [Bool.false_eq_true,↓reduceIte] <;> fun_prop

theorem cross_sq (q : GroupQ) :
    cross false q^2 + cross true q^2 = t q * (1-t q) := by
  rw [second]
  simp only [cross,Bool.false_eq_true,↓reduceIte,t]
  ring

def mixQ (i : Bool) (x : ℝ) : ℍ :=
  ⟨Real.cos x,0,if i then 0 else Real.sin x,if i then Real.sin x else 0⟩

theorem mix_unit (i : Bool) (x : ℝ) : ‖mixQ i x‖ = 1 := by
  have k : ‖mixQ i x‖^2 = 1 := by
    rw [norm_components]
    cases i <;> simp [mixQ,add_comm]
  nlinarith [norm_nonneg (mixQ i x)]

def mix (i : Bool) (x : ℝ) := Haar.unit (mixQ i x) (mix_unit i x)

theorem continuous_four {X : Type*} [TopologicalSpace X] {f g h k : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) (hk : Continuous k) :
    Continuous (fun x => (⟨f x,g x,h x,k x⟩ : ℍ)) := by
  have r : (fun x => (⟨f x,g x,h x,k x⟩ : ℍ)) =
      fun x => f x • (1 : ℍ) + g x • (⟨0,1,0,0⟩ : ℍ) +
        h x • (⟨0,0,1,0⟩ : ℍ) + k x • (⟨0,0,0,1⟩ : ℍ) := by
    ext <;> simp
  rw [r]
  fun_prop

@[fun_prop] theorem continuous_mix (i : Bool) : Continuous (mix i) := by
  apply Continuous.subtype_mk
  unfold mixQ
  cases i <;> simp only [Bool.false_eq_true,↓reduceIte] <;> apply continuous_four <;> fun_prop

theorem mix_zero (i : Bool) : mix i 0 = 1 := by
  apply Subtype.ext
  change mixQ i 0 = 1
  cases i <;> ext <;> simp [mixQ]

end KSVacuum.Quadrature.Hopf
