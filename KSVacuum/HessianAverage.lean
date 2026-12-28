import KSVacuum.HessianInterior

/-!
# Averages of families with a common local bound
-/

noncomputable section
open Finset Real intervalIntegral
namespace KSVacuum.Hessian
open Cube.Matrix Matrix

variable {I J : Type} [Fintype I] [Fintype J]
variable {α C c η M a b L U V B : ℝ} {k : ℕ}

variable {H K : Mat I} {G : Grid I}
variable [DecidableEq I]
open _root_.Unitary
variable {s : H.IsHermitian} {f g : ℝ → ℝ}
open scoped MatrixOrder
variable {A : ℝ → Mat I}

def integral (A : ℝ → Mat I) : Mat I := Matrix.of fun i j => ∫ t in (0:ℝ)..1, A t i j

def Regular (A : ℝ → Mat I) := ∀ i j, ContinuousOn (fun t => A t i j) (Set.uIcc 0 1)

omit [DecidableEq I] in
theorem integral_rows (h : Regular A) (p : ∀ t ∈ Set.Icc (0:ℝ) 1, G.Rows α M (A t)) :
    G.Rows α M (integral A) := by
  intro i
  let F := fun (j : I) (t : ℝ) => exp (α*G.d i j) * |A t i j|
  have e (j : I) : ContinuousOn (F j) (Set.uIcc 0 1) :=
    continuousOn_const.mul (h i j).abs
  have l : ContinuousOn (fun t => ∑ j, F j t) (Set.uIcc 0 1) :=
    continuousOn_finsetSum _ (fun j _ => e j)
  calc
    _ ≤ ∑ j, ∫ t in (0:ℝ)..1, F j t := by
      refine sum_le_sum fun j _ => ?_
      rw [integral,Matrix.of_apply]
      unfold F
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs zero_le_one) (exp_pos _).le
    _ = ∫ t in (0:ℝ)..1, ∑ j, F j t :=
      (integral_finsetSum (fun j _ => (e j).intervalIntegrable)).symm
    _ ≤ ∫ _t in (0:ℝ)..1, M :=
      integral_mono_on zero_le_one l.intervalIntegrable continuousOn_const.intervalIntegrable
        (fun t ht => p t ht i)
    _ = _ := by simp

omit [DecidableEq I] in
theorem integral_bound (h : Regular A) (p : ∀ t ∈ Set.Icc (0:ℝ) 1, G.Bound α M (A t)) :
    G.Bound α M (integral A) :=
  ⟨integral_rows h (fun t ht => (p t ht).1),
    integral_rows (A:=fun t => (A t)ᵀ) (fun i j => h j i) (fun t ht => (p t ht).2)⟩

omit [Fintype I] [DecidableEq I] in
theorem integral_sub {B : ℝ → Mat I} (h : Regular A) (p : Regular B) :
    integral A - integral B = integral (fun t => A t - B t) := by
  ext i j
  simp only [integral,Matrix.of_apply,Matrix.sub_apply]
  rw [intervalIntegral.integral_sub (h i j).intervalIntegrable (p i j).intervalIntegrable]

theorem Path.regular (e : Path f g) (p : H.PosDef) :
    Regular (fun t => (pencil H (f t) (g t))⁻¹) := by
  intro i j
  let s := p.isHermitian
  let U := s.eigenvectorUnitary.val
  have a : ContinuousOn (fun t => ∑ k, U i k * (f t*s.eigenvalues k + g t)⁻¹ *
      (star U) k j) (Set.uIcc 0 1) :=
    continuousOn_finsetSum _ (fun k _ => (continuousOn_const.mul
      (e.continuous (p.eigenvalues_pos k))).mul continuousOn_const)
  apply a.congr
  intro t ht
  rw [Set.uIcc_of_le zero_le_one] at ht
  obtain ⟨u,v,w⟩ := e.positive t ht
  dsimp only
  rw [inverse_eval p u v w,entry_eval]

theorem Path.eval (e : Path f g) (p : H.PosDef) :
    p.isHermitian.cfc (average f g) = integral (fun t => (pencil H (f t) (g t))⁻¹) :=
  Matrix.ext (e.entries p)

end KSVacuum.Hessian
