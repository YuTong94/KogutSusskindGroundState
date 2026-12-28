import KSVacuum.EllipticHyperbolic

/-!
# Time differentiation of the bridge and the divided differences
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open scoped InnerProductSpace ComplexConjugate
open LinearMap
variable {k N : ℕ} [NeZero N] {q z : Triple} {c p t τ : ℝ} {D : ℂ}

theorem bridge_deriv (x t : ℝ) : HasDerivAt (fun s => bridge s x) (jet t x) t := by
  by_cases h : x = 0
  · simpa [h,jet,damp,bridge] using hasDerivAt_id' t
  simp only [bridge,ite_eq_right h,jet,damp]
  have d := (((hasDerivAt_id' t).mul_const x).sinh).div_const (sinh x)
  convert d using 1
  ring

theorem jet_deriv (x t : ℝ) : HasDerivAt (fun s => jet s x) (x^2*bridge t x) t := by
  by_cases h : x = 0
  · simpa [h,jet,damp] using hasDerivAt_const t (1:ℝ)
  simp only [bridge,ite_eq_right h,jet,damp]
  have d := (((hasDerivAt_id' t).mul_const x).cosh).const_mul (x/sinh x)
  convert d using 1
  ring

theorem bridge_all (t x : ℝ) : t * (damp x / damp (t*x)) = bridge t x := by
  by_cases h : x = 0
  · simp [h,damp,bridge]
  by_cases u : t = 0
  · simp [u,h,bridge]
  have a := mul_ne_zero u h
  have b : sinh x ≠ 0 := mt sinh_eq_zero.mp h
  have d : sinh (t*x) ≠ 0 := mt sinh_eq_zero.mp a
  rw [damp,damp,ite_eq_right h,ite_eq_right a,bridge,ite_eq_right h]
  field_simp

theorem slopeBridge_all (c t : ℝ) (hp : p ≠ 0) :
    slopeBridge c t p = (t-bridge t (c*p))/p^2 := by
  rw [slopeBridge,quotient,ite_eq_right hp,← bridge_all]
  ring

theorem bridge_all_identity (c t p : ℝ) :
    p^2*slopeBridge c t p = t-bridge t (c*p) := by
  by_cases h : p = 0
  · simp [h,bridge]
  rw [slopeBridge_all c t h]
  field_simp

theorem slopeBridge_deriv (c t p : ℝ) :
    HasDerivAt (fun s => slopeBridge c s p) (-slopeJet c t p) t := by
  by_cases h : p = 0
  · simp only [h,slopeBridge_zero,slopeJet,ite_true]
    have d := hasDerivAt_id' t
    convert ((d.mul ((d.pow 2).const_sub 1)).mul_const (c^2)).div_const 6 using 1
    norm_num
    ring
  simp only [slopeBridge_all _ _ h,slopeJet,ite_eq_right h]
  convert ((hasDerivAt_id' t).sub (bridge_deriv (c*p) t)).div_const (p^2) using 1
  ring

theorem slopeJet_deriv (c t p : ℝ) :
    HasDerivAt (fun s => slopeJet c s p) (c^2*bridge t (c*p)) t := by
  by_cases h : p = 0
  · simp only [h,slopeJet,ite_true,mul_zero,bridge]
    convert ((((hasDerivAt_id' t).pow 2).div_const 2).sub_const (1/6)).const_mul (c^2) using 1
    norm_num
  simp only [slopeJet,ite_eq_right h]
  convert ((jet_deriv (c*p) t).sub_const 1).div_const (p^2) using 1
  field_simp

theorem bridge_zero (x : ℝ) : bridge 0 x = 0 := by simp [bridge]

theorem bridge_one (x : ℝ) : bridge 1 x = 1 := by
  by_cases h : x = 0
  · simp [h,bridge]
  simp [bridge,h]

theorem slopeBridge_start (c p : ℝ) : slopeBridge c 0 p = 0 := by simp [slopeBridge]

theorem slopeBridge_end (c p : ℝ) : slopeBridge c 1 p = 0 := by
  by_cases h : p = 0
  · simp [h,slopeBridge_zero]
  rw [slopeBridge_all _ _ h,bridge_one,sub_self,zero_div]

end KSVacuum.Uneven.Slab.Elliptic
