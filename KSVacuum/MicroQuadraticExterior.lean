import KSVacuum.MicroQuadraticDecay
import KSVacuum.MicroQuadraticLocal
import KSVacuum.MicroLocalField
import KSVacuum.VarianceSymmetryExterior

/-!
# Exponential exterior influence at order zero on the physical spacetime torus
-/

noncomputable section
open Filter Topology Finset MeasureTheory
open scoped Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
open Physical Physical.PW.Micro MicroEuler
variable {N M T : ℕ} [NeZero N] [NeZero M] [NeZero T]
  {r c S δ : ℝ} {U : Edge N M T → GroupQ}

open MicroEuler.Locality

omit [NeZero T] in
theorem energy_based (U : Edge N M T → GroupQ) (x : Vert N M T) :
    energyAt r c U x =
      based (x.1,x.2.1) r c (pointData U x.2.2 c) := by
  rw [based_eq]
  rfl

def classicalPrice (r c : ℝ) :=
  2 * siteConstant c pathRadius + siteConstant c pathRadius * (‖projectQ‖*(2*r))

variable (w : Slab r S c) (d : c ≤ r/2) (e : δ ≤ S)
  {q : ℝ} (p : Level q) (u : ratio r ≤ q)
include w d e p u

omit [NeZero T] in
theorem energy_change (x : Vert N M T) (n : ℕ)
    (U V : Edge N M T → GroupQ) (b : Curvature U δ) (g : Curvature V δ)
    (h : Rect.Agree x n U V) :
    |energyAt r c U x - energyAt r c V x| ≤ classicalPrice r c * q^((n-3)/2) := by
  have s := w.short.toSmall
  have i := (point_box w d e b x.2.2).admissible half_level s
  have j := (point_box w d e g x.2.2).admissible half_level s
  have a := siteConstant_nonneg c pathRadius
  have v := s.pos
  rw [energy_based,energy_based,classicalPrice]
  by_cases l : n < 3
  · rw [show (n-3)/2 = 0 by omega,pow_zero,mul_one]
    refine (abs_sub _ _).trans ((add_le_add (based_bound s i _ c) (based_bound s j _ c)).trans ?_)
    rw [← two_mul]
    exact le_add_of_nonneg_right (by positivity)
  have t := point_agree (a := 1+(n-3)/2) h (by omega) c
  refine (based_change s i j p u t c).trans ?_
  rw [add_mul]
  refine le_add_of_nonneg_of_le (by have := p.pos; positivity) ?_
  exact le_of_eq (by ring)

theorem energy_exterior :
    ∃ μ E : ℝ, 0 < μ ∧ 0 ≤ E ∧
      ∀ {N M T : ℕ} [NeZero N] [NeZero M] [NeZero T],
        ExteriorAt (fun U : Edge N M T → GroupQ => energyAt r c U) δ μ E := by
  have b : 0 ≤ classicalPrice r c := by
    have := siteConstant_nonneg c pathRadius
    have := w.short.pos
    unfold classicalPrice
    positivity
  refine ⟨-Real.log q/2,classicalPrice r c * (q^2)⁻¹,short_rate p,by positivity,?_⟩
  intro N M T _ _ _ x n U V i j h
  rw [mul_assoc]
  exact (energy_change w d e p u x n U V i j h).trans
    (mul_le_mul_of_nonneg_left (short_decay p n) b)

end KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
