import KSVacuum.CoarseFrameRegime
import KSVacuum.CoarseFrameLine

/-!
# Covariant nearest-neighbor differences before radial projection
-/

noncomputable section
open Finset
open scoped Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.CoarseFrame

open TreeChart

variable {N M T D : ℕ} {U : Edge N M T → GroupQ} {f g : Vert N M T → ℍ}
  {L H : ℝ}

def Control (U : Edge N M T → GroupQ) (D : ℕ) (L : ℝ) (f : Vert N M T → ℍ) :=
  ∀ e, ‖f e.1 * reprQ (U e) - f (tip e)‖ ≤ L/(D:ℝ)

theorem control_zero (U : Edge N M T → GroupQ) (D : ℕ) : Control U D 0 0 := by
  intro e
  simp

theorem Control.add (b : Control U D L f) (c : Control U D H g) :
    Control U D (L+H) (f+g) := by
  intro e
  rw [Pi.add_apply,Pi.add_apply,add_mul,add_sub_add_comm,add_div]
  exact (norm_add_le ..).trans (add_le_add (b e) (c e))

theorem Control.norm_change (b : Control U D L f) (e : Edge N M T) :
    |‖f e.1‖ - ‖f (tip e)‖| ≤ L/(D:ℝ) := by
  simpa only [norm_mul,repr_unit,mul_one] using
    (abs_norm_sub_norm_le (f e.1 * reprQ (U e)) (f (tip e))).trans (b e)

theorem Control.variation (b : Control U D L f) (x : Vert N M T) (F : Offset → ℝ)
    (k : ∀ z, InBox z D → F z = ‖f (arrive x z)‖) : Variation D (L/D) F := by
  intro z i a c
  rw [k z a,k _ c,arrive_advance,shift_one]
  exact b.norm_change (arrive x z,i)

theorem taper_change {a b r : ℝ} {q u v : ℍ}
    (ha : a ∈ Set.Icc (0:ℝ) 1) (h : |a-b| ≤ r)
    (s : ‖q‖ ≤ 1) (t : ‖v‖ = 1) (g : ‖u-v‖ ≤ 4*r) :
    ‖a • (q*u) - b • (q*v)‖ ≤ 5*r := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (a • (q*v)) _).trans ?_
  rw [← smul_sub,← mul_sub,← sub_smul,norm_smul,norm_smul,Real.norm_eq_abs,
    Real.norm_eq_abs,norm_mul,norm_mul,t,mul_one,abs_of_nonneg ha.1]
  have e := (mul_le_of_le_one_left (norm_nonneg (u-v)) s).trans g
  have d := (mul_le_of_le_one_left (mul_nonneg (norm_nonneg q) (norm_nonneg (u-v))) ha.2).trans e
  have j := (mul_le_of_le_one_right (abs_nonneg (a-b)) s).trans h
  linarith only [d,j]

end KSVacuum.Haar.Forest.Rect.CoarseFrame
