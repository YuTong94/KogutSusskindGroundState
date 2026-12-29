import KSVacuum.EllipticPeriodicHodge

/-!
# The shared magnetic trace from the real-time equations without time Fourier assumptions
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open MeasureTheory Filter LinearMap
open scoped InnerProductSpace ComplexConjugate Topology
variable {n b d k N m L : ℕ} {i j : ℤ}
namespace PeriodicGrid

open Exhaustion
open Fin.CommRing
variable {T M l : ℕ} [NeZero N] [NeZero T]
  {B c α R t H : ℝ} {a : Fin 3} {S : Fin T → Slice N} {P Q U V : Slice N}

omit [NeZero N] in
theorem coefficients (hc : 0 < c) {p : ℝ} (hp : 0 ≤ p) :
    green c p * (2+2*slopeCosh c p*p^2) = c ∧
    green c p * (-1+slopeDamp c p*p^2) + c/2 * reflect (c*p) = 0 := by
  have q (t : ℝ) : green c p * (2*(1-t) + (2*slopeCosh c p+2*t*slopeDamp c p)*p^2) +
      c * reflect (c*p)*t = c := by
    rw [← stiffness_split hc hp t]
    have h := green_identity hc hp t
    field_simp at h
    linear_combination h
  constructor
  · simpa using q 0
  linear_combination (q 1 - q 0) / 2

omit [NeZero N] in
theorem trace_mode (hc : 0 < c) {p : ℝ} (hp : 0 ≤ p) (x y w v : ℂ)
    (e : (c:ℂ)*v = (w-x)-(y-w) + (p:ℂ)^2 *
      (2 * ((slopeCosh c p:ℂ)*w) + (slopeDamp c p:ℂ) * (x+y))) :
    w = (green c p:ℂ) * v + ((1/2:ℝ):ℂ) *
      ((reflect (c*p):ℂ) * x + (reflect (c*p):ℂ) * y) := by
  have s := congrArg Complex.ofReal (coefficients hc hp).1
  have r := congrArg Complex.ofReal (coefficients hc hp).2
  apply mul_left_cancel₀ (show (c:ℂ) ≠ 0 by exact_mod_cast hc.ne')
  push_cast at s r ⊢
  linear_combination -(green c p:ℂ) * e - w * s - (x+y) * r

omit [NeZero N] in
theorem curl2_add (k : ℕ) (x y s t : Nodes N) :
    curl2 k (x+s) (y+t) = curl2 k x y + curl2 k s t := by
  simp only [curl2,map_add]
  abel

omit [NeZero N] in
theorem curl2_smul (k : ℕ) (x y : Nodes N) (c : ℂ) :
    curl2 k (c • x) (c • y) = c • curl2 k x y := by
  simp only [curl2,map_smul,smul_sub]

theorem curl_equation (h : ∀ a, a ≠ 2 → Spatial k c a P Q U) :
    (c:ℂ) • magneticCurl k N Q.force =
      (magneticCurl k N Q.field - magneticCurl k N P.field) -
        (magneticCurl k N U.field - magneticCurl k N Q.field) +
      radial k N (fun p => p^2) ((2:ℂ) • radial k N (slopeCosh c) (magneticCurl k N Q.field) +
        radial k N (slopeDamp c) (magneticCurl k N P.field + magneticCurl k N U.field)) := by
  have a := h 0 (by decide)
  have b := h 1 (by decide)
  unfold Spatial at a b
  have z := congrArg₂ (curl2 k) a b
  rw [curl2_smul,curl2_add,curl2_diff,velocity_curl,velocity_curl] at z
  rw [← curl_rotate]
  exact z

theorem trace (hc : 0 < c) (h : ∀ a, a ≠ 2 → Spatial k c a P Q U) :
    magneticCurl k N Q.field = magneticTrace k c P Q U := by
  apply (freq N).injective
  funext i j
  have r := congrArg (fun u => freq N u i j) (curl_equation h)
  simp only [magneticTrace,traceGreen,map_smul,map_sub,map_add,Pi.smul_apply,
    Pi.sub_apply,Pi.add_apply,smul_eq_mul,radial_freq,Complex.ofReal_pow] at r ⊢
  apply trace_mode hc (fineWave_nonneg k i j)
  rw [r]
  ring

end PeriodicGrid

end KSVacuum.Uneven.Slab.Elliptic
