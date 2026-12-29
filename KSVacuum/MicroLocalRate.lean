import KSVacuum.MicroLocalDomain

/-!
# Conversion from radius twice the comparison radius to any prescribed exponential rate
-/

noncomputable section
open Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler.Locality

open scoped Quaternion RealInnerProductSpace
open PW.Micro
variable {N M : ℕ} [NeZero N] [NeZero M]
open Finset Haar
variable {x y : Input N M} {r k l q C : ℝ}
variable {p : ℝ}

def faster (p : ℝ) := p^2/18

theorem Level.faster_level (u : Level p) : Level (Locality.faster p) := by
  unfold Locality.faster
  have := u.pos
  exact ⟨by positivity,by nlinarith [u.top]⟩

theorem Level.count (u : Level p) : 9*faster p ≤ 1/2 := by
  unfold faster
  nlinarith [u.pos,u.top]

theorem Level.shrink (_u : Level p) : 9*faster p ≤ p^2 := by
  unfold faster
  nlinarith [sq_nonneg p]

theorem half_rate (u : Level p) (h : q ≤ p^2) (h₀ : 0 ≤ q) (c : 0 ≤ C) (n : ℕ) :
    C*q^(n/2) ≤ C/p*p^n := by
  rw [div_mul_eq_mul_div,le_div_iff₀ u.pos,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ c
  calc
    _ ≤ (p^2)^(n/2)*p := by have := u.pos; gcongr
    _ = p^(2*(n/2)+1) := by rw [pow_succ p (2*(n/2)),pow_mul]
    _ ≤ p^n := pow_le_pow_of_le_one u.pos.le u.top.le (by omega)

end KSVacuum.Physical.MicroEuler.Locality
