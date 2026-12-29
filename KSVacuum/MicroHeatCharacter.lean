import KSVacuum.MicroHeatAngular
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# The class angle and the real Peter–Weyl shell
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

open Quadrature.Hopf

def classAngle (p : GroupQ) := arccos (a p)

def geodesic (p q : GroupQ) := 2*classAngle (p*q⁻¹)

theorem classAngle_range (p : GroupQ) : classAngle p ∈ Set.Icc (0:ℝ) π :=
  ⟨arccos_nonneg _,arccos_le_pi _⟩

@[fun_prop] theorem classAngle_continuous : Continuous classAngle :=
  continuous_arccos.comp continuous_a

theorem classAngle_cos (p : GroupQ) : cos (classAngle p) = a p := by
  have h : a p ^ 2 ≤ 1 := by nlinarith [sum_sq p,sq_nonneg (b p),sq_nonneg (c p),sq_nonneg (d p)]
  exact cos_arccos (by nlinarith) (by nlinarith)

theorem classAngle_comm (p q : GroupQ) : classAngle (p*q) = classAngle (q*p) := by
  unfold classAngle a
  congr 1
  rw [map_mul,map_mul,Quaternion.re_mul,Quaternion.re_mul]
  ring

theorem diagonal_choice (p : GroupQ) (h : B p = 0) :
    A p = phase (classAngle p) ∨ A p = conj (phase (classAngle p)) := by
  have l : c p = 0 := congrArg Complex.re h
  have m : d p = 0 := congrArg Complex.im h
  have q := sum_sq p
  rw [l,m] at q
  have r := sin_sq_add_cos_sq (classAngle p)
  rw [classAngle_cos] at r
  have u : b p ^ 2 = sin (classAngle p) ^ 2 := by linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp u with t|t
  · left
    exact Complex.ext (by rw [phase_re,classAngle_cos]; rfl) (t.trans (phase_im _).symm)
  right
  apply Complex.ext
  · rw [Complex.conj_re,phase_re,classAngle_cos]
    rfl
  rw [Complex.conj_im,phase_im]
  exact t

theorem trace_diagonal (n : ℕ) (p : GroupQ) (h : B p = 0) :
    trace n p = spinSum (A p) n := by
  rw [trace,spinSum,← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun i _ => ?_
  rw [diag_spin p h,ite_eq_left rfl,character,mul_comm]

theorem trace_angular (n : ℕ) (p : GroupQ) :
    (trace n p).re = angular (classAngle p) n := by
  obtain ⟨u,z,h,rfl⟩ := diagonalize p
  rw [trace_comm n (u*z),classAngle_comm (u*z),← mul_assoc,inv_mul_cancel,one_mul,
    trace_diagonal n z h,angular]
  rcases diagonal_choice z h with e|e
  · rw [e]
  rw [e,spinSum_conj,Complex.conj_re]

theorem shell_angular (n : ℕ) (p q : GroupQ) :
    (shell n p q).re = ((n:ℝ)+1)*angular (classAngle (p*q⁻¹)) n := by
  rw [shell_eq,Complex.mul_re,trace_angular]
  simp

end KSVacuum.Physical.PW.Micro
