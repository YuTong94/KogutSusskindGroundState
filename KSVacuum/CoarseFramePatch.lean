import KSVacuum.CoarseFrameControl
import KSVacuum.CoarseFrameBump

/-!
# Adding one local perturbation with vanishing boundary values
-/

noncomputable section
open Finset
open scoped Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.CoarseFrame

open TreeChart
variable {N M T D : ℕ} [NeZero N] [NeZero M] [NeZero T]
  {δ : ℝ} {U : Edge N M T → GroupQ} {x y : Vert N M T} {z : Offset} {q : ℍ}

def patch (U : Edge N M T → GroupQ) (D : ℕ) (x : Vert N M T) (q : ℍ)
    (y : Vert N M T) := bump D x y • (q * reprQ (transport U x y))

omit [NeZero N] [NeZero M] [NeZero T] in
theorem patch_bound (U : Edge N M T → GroupQ) (D : ℕ) (x : Vert N M T) (q : ℍ)
    (y : Vert N M T) : ‖patch U D x q y‖ ≤ ‖q‖ := by
  have b : bump D x y ∈ Set.Icc (0:ℝ) 1 := ramp_bound ..
  rw [patch,norm_smul,norm_mul,repr_unit,mul_one,Real.norm_eq_abs,abs_of_nonneg b.1]
  exact mul_le_of_le_one_left (norm_nonneg _) b.2

theorem patch_support (h : 0 < D) (w : patch U D x q y ≠ 0) :
    Near (2*D-1) x y := by
  apply (Mesh.torus_iff _ _).mp
  by_contra! b
  exact w (by rw [patch,bump_zero h (by omega),zero_smul])

variable (a : Regime D δ U)
include a

theorem Regime.core (x : Vert N M T) (q : ℍ) (v : InBox z D) :
    patch U D x q (arrive x z) = q * reprQ (ordered x z U) := by
  rw [patch,bump_one a.pos (arrive_near x z v),one_smul,a.at_offset x v]

theorem Regime.patch_control (x : Vert N M T) (s : ‖q‖ ≤ 1) :
    Control U D 5 (patch U D x q) := by
  intro e
  by_cases b : patch U D x q e.1 = 0 ∧ patch U D x q (tip e) = 0
  · rw [b.1,b.2,zero_mul,sub_zero,norm_zero]
    positivity
  have d := a.pos
  have g : Near (2*D) x e.1 ∧ Near (2*D) x (tip e) := by
    rcases not_and_or.mp b with l|l
    · have t := patch_support d l
      exact ⟨t.mono (by omega),t.join (near_tip _) (by omega)⟩
    have t := patch_support d l
    exact ⟨t.join (near_tip _).symm (by omega),t.mono (by omega)⟩
  rw [patch,patch,smul_mul_assoc,mul_assoc]
  have u := a.transport_step g.1 g.2
  rw [show (4:ℝ)/D = 4*(1/D) by ring] at u
  rw [show (5:ℝ)/D = 5*(1/D) by ring]
  exact taper_change (ramp_bound ..) (bump_step d _ _) s (repr_unit _) u

end KSVacuum.Haar.Forest.Rect.CoarseFrame
