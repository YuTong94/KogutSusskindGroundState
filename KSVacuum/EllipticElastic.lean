import KSVacuum.EllipticBoundary

/-!
# The exact Fourier symbol of the constrained elastic force
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open scoped InnerProductSpace ComplexConjugate
open LinearMap
variable {k N : ℕ} [NeZero N] {q z : Triple} {c p t τ : ℝ} {D : ℂ}

/-- The unprojected matrix K_el, including the third row. -/
def elastic (c t : ℝ) (q z : Triple) : Triple :=
  let a : ℂ := (c:ℂ)⁻¹
  let b : ℂ := stiffness c (momentum q) t
  ![a*conj (q 2)*timeX q z - b*conj (q 1)*spatial q z,
    a*conj (q 2)*timeY q z + b*conj (q 0)*spatial q z,
    -a*(conj (q 0)*timeX q z + conj (q 1)*timeY q z)]

theorem root_dot {x : ℝ} (hx : 0 ≤ x) (a b : ℂ) :
    conj ((√x:ℂ)*a) * ((√x:ℂ)*b) = (x:ℂ)*conj a*b := by
  rw [map_mul,Complex.conj_ofReal]
  have e : (√x:ℂ)^2 = (x:ℂ) := by exact_mod_cast Real.sq_sqrt hx
  linear_combination conj a * b * e

theorem response_dot (hc : 0 < c) (ht : t ∈ Set.Icc (-1:ℝ) 1) (q u z : Triple) :
    dot (response c t q u) (response c t q z) = dot u (elastic c t q z) := by
  have b := (stiffness_pos hc (show 0 ≤ momentum q from sqrt_nonneg _) ht).le
  simp only [dot,response,coe_mk,AddHom.coe_mk,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val,root_dot b,root_dot (inv_nonneg.mpr hc.le),
    Complex.ofReal_inv]
  simp [elastic,timeX,timeY,spatial]
  ring

abbrev coeffs (N : ℕ) [NeZero N] := (field N).trans (modes N)

theorem elastic_freq (hc : 0 < c) (ht : t ∈ Set.Icc (-1:ℝ) 1)
    (k : ℕ) (D : ℂ) (v : Fields N) :
    coeffs N (adjoint (A k D c t N) (A k D c t N v)) =
      fun i j => elastic c t (symbol k D i j) (coeffs N v i j) := by
  let u := (coeffs N).symm (fun i j => elastic c t (symbol k D i j) (coeffs N v i j))
  suffices adjoint (A k D c t N) (A k D c t N v) = u by
    rw [this]
    exact LinearEquiv.apply_symm_apply _ _
  apply ext_inner_left ℂ
  intro w
  rw [adjoint_inner_right]
  apply mul_left_cancel₀ (show (N:ℂ)^2 ≠ 0 by exact pow_ne_zero _ (by exact_mod_cast NeZero.ne N))
  rw [field_frequency,field_frequency,A_apply,A_apply,modes_factor,modes_factor]
  change _ = ∑ i, ∑ j, dot (coeffs N w i j) (coeffs N u i j)
  have su : coeffs N u = fun i j => elastic c t (symbol k D i j) (coeffs N v i j) :=
    LinearEquiv.apply_symm_apply _ _
  rw [su]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => response_dot hc ht _ _ _

theorem force_time (hc : 0 < c) (t : ℝ) (q z : Triple) :
    conj (q 0)*timeX q z + conj (q 1)*timeY q z = -(c:ℂ)*elastic c t q z 2 := by
  have e : (c:ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  simp [elastic]
  field_simp

theorem force_curl (c t : ℝ) (q z : Triple) :
    spatial q (elastic c t q z) =
      ((c:ℂ)⁻¹*conj (q 2)*q 2 + (stiffness c (momentum q) t:ℂ)*(momentum q:ℂ)^2)*
      spatial q z := by
  have u : (momentum q:ℂ)^2 = conj (q 0)*q 0 + conj (q 1)*q 1 := by
    rw [Complex.conj_mul',Complex.conj_mul']
    exact_mod_cast momentum_sq q
  rw [u]
  simp [elastic,spatial,timeX,timeY]
  ring

end KSVacuum.Uneven.Slab.Elliptic
