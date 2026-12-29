import KSVacuum.MicroEulerSmooth

/-!
# Pointwise action of a continuous family of linear operators on continuous sections
-/

noncomputable section
open Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler

variable {T E F : Type} [TopologicalSpace T] [CompactSpace T]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]

def sectionApply (A : C(T,E →L[ℂ] F)) (x : C(T,E)) : C(T,F) :=
  ⟨fun t => (A t) (x t),A.continuous.clm_apply x.continuous⟩

def sectionLinear (A : C(T,E →L[ℂ] F)) : C(T,E) →ₗ[ℂ] C(T,F) where
  toFun := sectionApply A
  map_add' x y := ContinuousMap.ext fun t => map_add (A t) (x t) (y t)
  map_smul' a x := ContinuousMap.ext fun t => map_smul (A t) a (x t)

def sectionPair : C(T,E →L[ℂ] F) →ₗ[ℂ] C(T,E) →ₗ[ℂ] C(T,F) where
  toFun := sectionLinear
  map_add' _ _ := by apply LinearMap.ext; intro; rfl
  map_smul' _ _ := by apply LinearMap.ext; intro; rfl

theorem sectionBound (A : C(T,E →L[ℂ] F)) (x : C(T,E)) :
    ‖sectionPair A x‖ ≤ 1 * ‖A‖ * ‖x‖ := by
  rw [one_mul]
  refine (ContinuousMap.norm_le (sectionApply A x)
    (mul_nonneg (norm_nonneg A) (norm_nonneg x))).mpr fun t => ?_
  exact ((A t).le_opNorm (x t)).trans (mul_le_mul (A.norm_coe_le_norm t)
    (x.norm_coe_le_norm t) (norm_nonneg (x t)) (norm_nonneg A))

def sectionAt (A : C(T,E →L[ℂ] F)) : C(T,E) →L[ℂ] C(T,F) :=
  LinearMap.mkContinuous (sectionPair A) (1 * ‖A‖) (sectionBound A)

def sectionFamily : C(T,E →L[ℂ] F) →ₗ[ℂ] C(T,E) →L[ℂ] C(T,F) where
  toFun := sectionAt
  map_add' _ _ := by apply ContinuousLinearMap.ext; intro; rfl
  map_smul' _ _ := by apply ContinuousLinearMap.ext; intro; rfl

theorem sectionFamily_bound (A : C(T,E →L[ℂ] F)) : ‖sectionFamily A‖ ≤ 1 * ‖A‖ := by
  apply (sectionAt A).opNorm_le_bound (mul_nonneg zero_le_one (norm_nonneg A))
  exact sectionBound A

def sectionL : C(T,E →L[ℂ] F) →L[ℂ] C(T,E) →L[ℂ] C(T,F) where
  toLinearMap := sectionFamily
  cont := AddMonoidHomClass.continuous_of_bound
    (sectionFamily (T := T) (E := E) (F := F)) 1 sectionFamily_bound

theorem sectionL_apply (A : C(T,E →L[ℂ] F)) (x : C(T,E)) (t : T) :
    sectionL A x t = A t (x t) := rfl

omit [CompactSpace T] [NormedSpace ℂ E] [NormedSpace ℂ F] in
def onPaths (f : E → F) (p : C(T,E)) : C(T,F) :=
  if b : Continuous (fun t => f (p t)) then ⟨_,b⟩ else 0

omit [CompactSpace T] [NormedSpace ℂ E] [NormedSpace ℂ F] in
theorem onPaths_val {p : C(T,E)} {f : E → F} (h : ∀ t, ContinuousAt f (p t)) (t : T) :
    onPaths f p t = f (p t) := by
  have u : Continuous (fun t => f (p t)) :=
    continuous_iff_continuousAt.mpr fun t => (h t).comp p.continuous.continuousAt
  rw [onPaths,dite_eq_left u]
  rfl

end KSVacuum.Physical.MicroEuler
