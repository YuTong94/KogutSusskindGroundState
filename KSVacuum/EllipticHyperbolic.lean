import KSVacuum.EllipticColumn

/-!
# Continuous multipliers for the transverse velocity and its time derivative
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open scoped InnerProductSpace ComplexConjugate
open LinearMap
variable {k N : ℕ} [NeZero N] {q z : Triple} {c p t τ : ℝ} {D : ℂ}

def jet (t x : ℝ) := damp x * cosh (t*x)
def slopeCosh (c p : ℝ) := if p = 0 then c^2/3 else (jet 1 (c*p) - 1)/p^2
def slopeJet (c t p : ℝ) :=
  if p = 0 then c^2*(t^2/2 - 1/6) else (jet t (c*p)-1)/p^2

theorem damp_identity (c p : ℝ) :
    p^2*slopeDamp c p = 1-damp (c*p) := by
  by_cases l : p = 0
  · simp [l,damp]
  rw [slopeDamp_eq l]
  field_simp

theorem bridge_identity (hc : 0 < c) (hp : 0 ≤ p) (ht : 0 ≤ t) :
    p^2*slopeBridge c t p = t-bridge t (c*p) := by
  rcases hp.eq_or_lt with rfl|hp
  · simp [bridge]
  rw [slopeBridge_eq hc hp ht]
  field_simp

theorem jet_identity (c t p : ℝ) :
    p^2*slopeJet c t p = jet t (c*p)-1 := by
  by_cases h : p = 0
  · simp [h,jet,damp]
  rw [slopeJet,ite_eq_right h]
  field_simp

theorem jet_one (c p : ℝ) : slopeJet c 1 p = slopeCosh c p := by
  unfold slopeJet slopeCosh
  split <;> ring

theorem jet_zero (c p : ℝ) : slopeJet c 0 p = -slopeDamp c p := by
  by_cases h : p = 0
  · rw [h,slopeDamp_zero,slopeJet,ite_eq_left rfl]
    ring
  rw [slopeJet,ite_eq_right h,slopeDamp_eq h,jet,zero_mul,cosh_zero,mul_one]
  ring

theorem stiffness_split (hc : 0 < c) (hp : 0 ≤ p) (t : ℝ) :
    c*stiffness c p t = 2*slopeCosh c p + 2*t*slopeDamp c p := by
  rcases hp.eq_or_lt with rfl|hp
  · rw [stiffness,ite_eq_left rfl,slopeCosh,ite_eq_left rfl,slopeDamp_zero]
    ring
  have h := mul_pos hc hp
  have j := sinh_pos_iff.mpr h
  rw [stiffness,ite_eq_right hp.ne',slopeCosh,ite_eq_right hp.ne',jet,one_mul,slopeDamp_eq hp.ne',
    damp,ite_eq_right h.ne']
  field_simp
  ring

theorem bridge_jet (x t : ℝ) :
    jet t x = bridge (1-t) x * damp x + bridge t x * jet 1 x := by
  by_cases h : x = 0
  · simp [h,bridge,jet]; ring
  have a : sinh x ≠ 0 := by simpa using h
  rw [bridge,ite_eq_right h,bridge,ite_eq_right h,jet,jet,one_mul,sub_mul,one_mul,sinh_sub]
  field_simp
  ring

theorem bridge_reflect (hc : 0 < c) (hp : 0 ≤ p) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    slopeJet c t p =
    -(slopeBridge c (1-t) p + slopeBridge c t p) -
      bridge (1-t) (c*p)*slopeDamp c p + bridge t (c*p)*slopeCosh c p := by
  rcases hp.eq_or_lt with rfl|hp
  · rw [slopeJet,ite_eq_left rfl,slopeBridge_zero,slopeBridge_zero,slopeDamp_zero,slopeCosh,
      ite_eq_left rfl,mul_zero,bridge,ite_eq_left rfl,bridge,ite_eq_left rfl]
    ring
  rw [slopeJet,ite_eq_right hp.ne',slopeBridge_eq hc hp (reverse_time ht).1,
    slopeBridge_eq hc hp ht.1,slopeDamp_eq hp.ne',slopeCosh,ite_eq_right hp.ne',
    bridge_jet (c*p) t]
  ring

end KSVacuum.Uneven.Slab.Elliptic
