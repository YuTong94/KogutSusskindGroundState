import KSVacuum.TimeHarmonic

/-!
# First-harmonic dependence of the energy operator, including the zero mode
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab

variable {x y p c t : ℝ}
open scoped ComplexConjugate

variable {k m N : ℕ} [NeZero m] [NeZero N] {g f : AxisMap k}
    (h : g.Regular m N) (p' : f.Regular m N)

open scoped InnerProductSpace
open LinearMap

variable {D : ℂ} {B : ℝ} (a : Parameters D c t B)

variable {D' : ℂ} {t' : ℝ} (a' : Parameters D' c t' B) {τ σ : ℝ}

variable {r s : ℝ → ℂ}

theorem harmonic_stiffness (c p : ℝ) :
    Harmonic (fun τ => (stiffness c p (cos τ) : ℂ)) := by
  by_cases h : p = 0
  · have e : (fun τ => (stiffness c p (cos τ) : ℂ)) =
        fun τ => (2*c/3:ℝ) + (cos τ:ℂ)*(c/3:ℝ) := by
      funext τ
      rw [stiffness,ite_eq_left h]
      push_cast
      ring
    rw [e]
    exact Harmonic.affine _ _
  let x := (2*p*cosh (c*p)/sinh (c*p) - 2/c)/p^2
  let y := (2/c-2*p/sinh (c*p))/p^2
  have e : (fun τ => (stiffness c p (cos τ) : ℂ)) = fun τ => (x:ℂ) + (cos τ:ℂ)*y := by
    funext τ
    rw [stiffness,ite_eq_right h]
    unfold x y
    push_cast
    ring
  rw [e]
  exact Harmonic.affine _ _

theorem weighted_inner {r : ℝ} (h : 0 ≤ r) (x y : ℂ) :
    conj (((√r:ℝ):ℂ)*x) * (((√r:ℝ):ℂ)*y) = r * (conj x * y) := by
  have a : ((√r:ℝ):ℂ)^2 = (r:ℂ) := by rw [← Complex.ofReal_pow,Real.sq_sqrt h]
  rw [map_mul,Complex.conj_ofReal]
  linear_combination (conj x*y)*a

theorem response_pair (hc : 0 < c) (ht : t ∈ Set.Icc (-1:ℝ) 1) (q z w : Triple) :
    dot (response c t q z) (response c t q w) =
      ((c⁻¹:ℝ):ℂ) * (conj (timeX q z) * timeX q w + conj (timeY q z) * timeY q w) +
      (stiffness c (momentum q) t:ℂ) * (conj (spatial q z) * spatial q w) := by
  have v := (stiffness_pos hc (show 0 ≤ momentum q by unfold momentum; positivity) ht).le
  simp only [dot,response,LinearMap.coe_mk,AddHom.coe_mk,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    weighted_inner (inv_nonneg.mpr hc.le),mul_add]
  congr 1
  exact weighted_inner v (spatial q z) (spatial q w)

theorem harmonic_channel (x y u v : ℂ) :
    Harmonic (fun τ => conj (timePhase τ * x-y) * (timePhase τ * u-v)) := by
  have h (τ : ℝ) (x y : ℂ) : timePhase τ * x-y = (-x-y) + wave τ*x := by
    unfold timePhase wave
    ring
  simp_rw [h]
  exact Harmonic.cross _ _ _ _

theorem harmonic_response (hc : 0 < c) (k : ℕ) (i j : ZMod N) (z w : Triple) :
    Harmonic fun τ =>
      dot (response c (cos τ) (symbol k (timePhase τ) i j) z)
        (response c (cos τ) (symbol k (timePhase τ) i j) w) := by
  simp_rw [fun τ => response_pair hc (show cos τ ∈ Set.Icc (-1:ℝ) 1 from
    ⟨neg_one_le_cos _,cos_le_one _⟩)]
  let q := symbol k 0 i j
  apply Harmonic.add
  · exact ((harmonic_channel (z 0) (q 0*z 2) (w 0) (q 0*w 2)).add
      (harmonic_channel (z 1) (q 1*z 2) (w 1) (q 1*w 2))).scale _
  have b := (harmonic_stiffness c (momentum q)).scale (conj (spatial q z) * spatial q w)
  simp_rw [mul_comm (conj (spatial q z) * spatial q w)] at b
  exact b

end KSVacuum.Uneven.Slab
