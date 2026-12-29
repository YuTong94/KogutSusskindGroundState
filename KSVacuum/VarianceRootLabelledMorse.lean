import KSVacuum.VarianceRootLabelledPartial
import KSVacuum.VarianceRootLabelledRoot
import KSVacuum.VarianceRootInverseCost
import KSVacuum.VarianceRootCenter

/-!
# A common scalar representation of the forward and inverse Morse coordinates
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Perturbed.Variance.Roots

open Hessian Hessian.Coordinates Matrix
open scoped MatrixOrder
variable {I A J : Type} [Fintype A] [Fintype J] [DecidableEq J]
    {G : Hessian.Grid I} {c : A → I} {ρ : J → I} {n r s : ℕ}
    {α β B C D L V R : ℝ} {T : (A → ℝ) → (J → ℝ) → ℝ}

abbrev mix {U : Type} (T : (A → ℝ) → (J → ℝ) → U) (x : (J ⊕ A) → ℝ) :=
  T (x ∘ Sum.inr) (x ∘ Sum.inl)

def mixedMin (R : ℝ) (T : (A → ℝ) → (J → ℝ) → ℝ) (y : A → ℝ) :=
  Coordinates.point R (T y)

def radialSite (R : ℝ) (T : (A → ℝ) → (J → ℝ) → ℝ) (t : ℝ) (x : (J ⊕ A) → ℝ) :=
  Sum.elim (mixedMin R T (x ∘ Sum.inr) + t • (x ∘ Sum.inl)) (x ∘ Sum.inr)

def radialMatrix (R : ℝ) (T : (A → ℝ) → (J → ℝ) → ℝ)
    (x : (J ⊕ A) → ℝ) (t : ℝ) :=
  Hessian.weight t • mix (fun y => matrix (T y)) (radialSite R T t x)

def meanMatrix (R : ℝ) (T : (A → ℝ) → (J → ℝ) → ℝ) :=
  mix (fun y => averaged R (T y))

def forwardMap (R : ℝ) (T : (A → ℝ) → (J → ℝ) → ℝ) :=
  mix (fun y => chart (averaged R (T y)))

def forwardJac (R : ℝ) (T : (A → ℝ) → (J → ℝ) → ℝ) :=
  mix (fun y => jacD (chart (averaged R (T y))))

def reverseMap (R : ℝ) (T : (A → ℝ) → (J → ℝ) → ℝ) :=
  mix (fun y => back (chart (averaged R (T y))) (closedBall 0 (R/2)))

def substituteFree (F : ((J ⊕ A) → ℝ) → J → ℝ) (x : (J ⊕ A) → ℝ) :=
  Sum.elim (F x) (x ∘ Sum.inr)

omit [DecidableEq J] [Fintype A] in
theorem radialSite_zero (e : mixedMin R T 0 = 0) (t : ℝ) : radialSite R T t 0 = 0 := by
  have z : ((0 : (J ⊕ A) → ℝ) ∘ Sum.inr) = 0 := rfl
  have u : ((0 : (J ⊕ A) → ℝ) ∘ Sum.inl) = 0 := rfl
  rw [radialSite,z,u,e,smul_zero,add_zero]
  funext i
  cases i <;> rfl

omit [DecidableEq J] [Fintype A] in
theorem meanMatrix_zero (e : mixedMin R T 0 = 0) :
    meanMatrix R T 0 = mix (fun y => matrix (T y)) 0 := by
  change averaged R (T 0) 0 = matrix (T 0) 0
  change Coordinates.point R (T 0) = 0 at e
  ext i j
  simp only [averaged,Hessian.radial,Hessian.integral,Hessian.weighted,Matrix.of_apply,
    smul_zero,e,add_zero,Matrix.smul_apply,smul_eq_mul,intervalIntegral.integral_mul_const,
    weight_mass,one_mul]

/-- Regularity used by the jet argument. All quantitative spatial hypotheses
will be made separately at the single flat field. -/
structure MorseGerm (R : ℝ) (T : (A → ℝ) → (J → ℝ) → ℝ) : Prop where
  centered : mixedMin R T 0 = 0
  weight : ∀ᶠ y in 𝓝 0, ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ i j,
    ContDiffAt ℝ ∞ (fun z : ((J ⊕ A) → ℝ) × ℝ => radialMatrix R T z.1 z.2 i j) (y,t)
  positive : PositiveNear 0 (meanMatrix R T)
  tangent : forwardJac R T 0 = CFC.sqrt (meanMatrix R T 0)
  segment : ∀ᶠ y in 𝓝 0, (∀ i j, ContDiffAt ℝ ∞ (fun z => CFC.sqrt (meanMatrix R T z) i j) y) ∧
    (∀ i j, ContDiffAt ℝ ∞ (fun z => forwardJac R T z i j) y) ∧
    (∀ t ∈ Set.Icc (0:ℝ) 1, (blend (CFC.sqrt (meanMatrix R T y)) (forwardJac R T y) t).det ≠ 0)
  inverse : ContDiffAt ℝ ∞ (reverseMap R T) 0
  origin : reverseMap R T 0 = 0
  solves : forwardMap R T ∘ substituteFree (reverseMap R T) =ᶠ[𝓝 0] fun y => y ∘ Sum.inl

end KSVacuum.Perturbed.Variance.Roots
