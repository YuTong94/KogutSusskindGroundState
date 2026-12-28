import KSVacuum.QuadraticInverse

/-!
# Integrating the quadratic form along a radial segment
-/

noncomputable section
open Finset Real
namespace KSVacuum.Hessian
open Cube.Matrix Matrix

variable {I J : Type} [Fintype I] [Fintype J]
variable {α C c η M a b L U V B : ℝ} {k : ℕ}

variable {H K : Mat I} {G : Grid I}
open Metric intervalIntegral
variable {A : ℝ → Mat I} {R : ℝ} {x y : I → ℝ}
  {Q : (I → ℝ) → Mat I} {E : (I → ℝ) → ℝ} {F : (I → ℝ) → (I → ℝ)}
  {t : ℝ}

def form (H : Mat I) (x : I → ℝ) := ∑ i, x i * act H x i

theorem Regular.form (h : Regular A) (x : I → ℝ) :
    ContinuousOn (fun t => Hessian.form (A t) x) (Set.uIcc 0 1) := by
  exact continuousOn_finsetSum _ (fun i _ => continuousOn_const.mul
    (continuousOn_finsetSum _ (fun j _ => (h i j).mul continuousOn_const)))

theorem integral_form (h : Regular A) (x : I → ℝ) :
    form (integral A) x = ∫ t in (0:ℝ)..1, form (A t) x := by
  let f (i j : I) (t : ℝ) := A t i j * x j
  have u (i j : I) : ContinuousOn (f i j) (Set.uIcc 0 1) := (h i j).mul continuousOn_const
  have w (i : I) : ContinuousOn (fun t => x i * ∑ j, f i j t) (Set.uIcc 0 1) :=
    continuousOn_const.mul (continuousOn_finsetSum _ (fun j _ => u i j))
  rw [form,show (fun t => form (A t) x) = (fun t => ∑ i, x i * ∑ j, f i j t) from rfl,
    integral_finsetSum (fun i _ => (w i).intervalIntegrable)]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_const_mul,integral_finsetSum (fun j _ => (u i j).intervalIntegrable)]
  simp only [act,integral,Matrix.of_apply,f,integral_mul_const]

theorem form_scale (H : Mat I) (a : ℝ) (x : I → ℝ) : form (a • H) x = a * form H x := by
  simp only [form,act,Matrix.smul_apply,smul_eq_mul,mul_assoc,← mul_sum,mul_left_comm (x _ : ℝ) a]

def weight (t : ℝ) := 2*(1-t)

theorem weight_range (ht : t ∈ Set.Icc (0:ℝ) 1) : 0 ≤ weight t ∧ weight t ≤ 2 := by
  unfold weight
  constructor <;> linarith [ht.1,ht.2]

theorem weight_mass : (∫ t in (0:ℝ)..1, weight t) = 1 := by
  unfold weight
  rw [integral_const_mul,intervalIntegral.integral_sub (f:=fun _ => (1:ℝ)) (g:=fun x => x) intervalIntegrable_const
    (by exact continuous_id.intervalIntegrable (μ:=MeasureTheory.volume) 0 1),integral_const,integral_id]
  norm_num

theorem averaged_lower (h : Regular A)
    (e : ∀ t ∈ Set.Icc (0:ℝ) 1, Lower (A t) (weight t*c)) :
    Lower (integral A) c := by
  intro x
  change c * _ ≤ form (integral A) x
  rw [integral_form h]
  have u : Continuous (fun t => weight t*c * ∑ i, (x i)^2) := by unfold weight; fun_prop
  have v := integral_mono_on zero_le_one (u.intervalIntegrable (μ:=MeasureTheory.volume) 0 1)
    (h.form x).intervalIntegrable (fun t ht => e t ht x)
  rwa [integral_mul_const,integral_mul_const,weight_mass,one_mul] at v

end KSVacuum.Hessian
