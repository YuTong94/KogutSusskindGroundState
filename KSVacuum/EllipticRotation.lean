import KSVacuum.EllipticODE

/-!
# The transverse adjoint and the spatial Hodge identity
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open scoped InnerProductSpace ComplexConjugate
open LinearMap
variable {k N : ℕ} [NeZero N] {q z : Triple} {c p t τ : ℝ} {D : ℂ}

def rotated (q : Triple) : Triple := ![-conj (q 1),conj (q 0),0]

theorem rotated_dot (q z : Triple) (w : ℂ) :
    dot z (fun a => rotated q a * w) = conj (spatial q z) * w := by
  simp [dot,spatial,rotated]
  ring

theorem rotated_curl (q : Triple) (w : ℂ) :
    spatial q (fun a => rotated q a * w) = (momentum q:ℂ)^2*w := by
  have e : (momentum q:ℂ)^2 = conj (q 0)*q 0 + conj (q 1)*q 1 := by
    rw [Complex.conj_mul',Complex.conj_mul']
    exact_mod_cast momentum_sq q
  rw [e]
  simp [rotated,spatial]
  ring

theorem rotate_freq (k : ℕ) (v : Nodes N) :
    coeffs N (adjoint (magneticCurl k N) v) =
      fun i j a => rotated (symbol k 0 i j) a * freq N v i j := by
  let u := (coeffs N).symm (fun i j a => rotated (symbol k 0 i j) a * freq N v i j)
  suffices adjoint (magneticCurl k N) v = u by
    rw [this]
    exact LinearEquiv.apply_symm_apply _ _
  apply ext_inner_left ℂ
  intro w
  rw [adjoint_inner_right]
  apply mul_left_cancel₀ (show (N:ℂ)^2 ≠ 0 by exact pow_ne_zero _ (by exact_mod_cast NeZero.ne N))
  rw [field_frequency,freq_pair]
  change _ = ∑ i, ∑ j, dot (coeffs N w i j) (coeffs N u i j)
  have su : coeffs N u = fun i j a => rotated (symbol k 0 i j) a * freq N v i j :=
    LinearEquiv.apply_symm_apply _ _
  rw [su]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [rotated_dot,mag_freq 0]
  rfl

def rotate (k : ℕ) (a : Fin 3) (N : ℕ) [NeZero N] : Nodes N →ₗ[ℂ] Nodes N :=
  (component a N).comp (adjoint (magneticCurl k N))

theorem rotate_at (k : ℕ) (a : Fin 3) (v : Nodes N) (i j : ZMod N) :
    freq N (rotate k a N v) i j = rotated (symbol k 0 i j) a * freq N v i j := by
  change coeffs N (adjoint (magneticCurl k N) v) i j a = _
  rw [rotate_freq]

theorem curl_rotate (k : ℕ) (v : Nodes N) :
    magneticCurl k N (adjoint (magneticCurl k N) v) = radial k N (fun p => p^2) v := by
  apply (freq N).injective
  funext i j
  rw [mag_freq 0,radial_freq,Complex.ofReal_pow]
  change spatial (symbol k 0 i j) (coeffs N (adjoint (magneticCurl k N) v) i j) = _
  rw [rotate_freq,rotated_curl]
  rfl

def current (q z : Triple) (a : Fin 3) := q 2 * z a - q a * z 2

theorem hodge (q z : Triple) (a : Fin 3) (w : a ≠ 2) :
    (momentum q:ℂ)^2 * current q z a =
    q a * (conj (q 0)*timeX q z + conj (q 1)*timeY q z) +
    rotated q a * (q 2 * spatial q z) := by
  have e : (momentum q:ℂ)^2 = conj (q 0)*q 0 + conj (q 1)*q 1 := by
    rw [Complex.conj_mul',Complex.conj_mul']
    exact_mod_cast momentum_sq q
  rw [e]
  fin_cases a <;> simp [rotated,current,spatial,timeX,timeY] at w ⊢ <;> ring

theorem space_force (hc : 0 < c) (t : ℝ) (q z : Triple) (a : Fin 3) (w : a ≠ 2) :
    (c:ℂ)*elastic c t q z a =
    conj (q 2)*current q z a + rotated q a *
      (((c*stiffness c (momentum q) t:ℝ):ℂ) * spatial q z) := by
  have he : (c:ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  fin_cases a <;> simp [elastic,rotated,current,timeX,timeY] at w ⊢
  all_goals field_simp
  ring

end KSVacuum.Uneven.Slab.Elliptic
