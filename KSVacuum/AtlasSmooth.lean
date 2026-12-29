import KSVacuum.HaarCoordinates

/-!
# Differentiating the exponential chart and its volume determinant
-/

/- Adapted from YuTong94/LatticeDiscretizationLGT. See docs/Sources.md. -/
noncomputable section
open NormedSpace Matrix
open scoped ContDiff
namespace KSVacuum.Atlas

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def SmoothLink (n : ℕ) (u : E → SU2) (x : E) :=
  ContDiffAt ℝ n (fun y => (u y : Q)) x

variable {n : ℕ} {x : E} {u v : E → SU2}

theorem SmoothLink.const (p : SU2) : SmoothLink n (fun _ => p) x :=
  contDiffAt_const

theorem SmoothLink.mul (hu : SmoothLink n u x) (hv : SmoothLink n v x) :
    SmoothLink n (fun y => u y * v y) x :=
  ContDiffAt.mul hu hv

theorem SmoothLink.inv (hu : SmoothLink n u x) :
    SmoothLink n (fun y => (u y)⁻¹) x := by
  have hh := inverse.contDiff.contDiffAt.comp x (show ContDiffAt ℝ n
    (fun y => (u y : Q)) x from hu)
  exact hh

theorem SmoothLink.log (hu : SmoothLink n u x) (i : Fin 3) :
    ContDiffAt ℝ n (fun y => component i (u y)) x := by
  have hh := (component_smooth i n).contDiffAt.comp x (show ContDiffAt ℝ n
    (fun y => (u y : Q)) x from hu)
  exact hh

theorem rotate_smooth (n : ℕ) (u : Color) : SmoothLink n rotate u := by
  have he : ContDiffAt ℝ ω (exp) (embed u) := (exp_analytic _).contDiffAt
  simp only [SmoothLink,rotate_val]
  exact (he.of_le (by exact le_top)).comp u embed.contDiff.contDiffAt


variable {I J X : Type} [Fintype I] [Fintype J] [DecidableEq I] [Fintype X] [DecidableEq X]
def unit (i : I) : I → ℝ := Pi.single i 1

def jacobian (f : (I → ℝ) → J → ℝ) (x : I → ℝ) : Matrix J I ℝ :=
  fun i j => fderiv ℝ f x (unit j) i

omit [Fintype J] in
theorem jacobian_apply (f : (I → ℝ) → J → ℝ) (x v : I → ℝ) :
    jacobian f x *ᵥ v = fderiv ℝ f x v := by
  have he : ∑ i, v i • unit i = v := by
    ext j
    simp [unit,Pi.single_apply]
  have hm := congrArg (fderiv ℝ f x) he
  rw [map_sum] at hm
  rw [← hm]
  ext j
  simp only [jacobian,Matrix.mulVec,dotProduct,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm]

theorem det_smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : E → Matrix X X ℝ} {z : E} {n : WithTop ℕ∞}
    (h : ∀ i j, ContDiffAt ℝ n (fun w => A w i j) z) :
    ContDiffAt ℝ n (fun w => (A w).det) z := by
  simp only [Matrix.det_apply']
  exact ContDiffAt.sum fun σ _ => contDiffAt_const.mul
    (contDiffAt_prod fun i _ => h (σ i) i)

end KSVacuum.Atlas
