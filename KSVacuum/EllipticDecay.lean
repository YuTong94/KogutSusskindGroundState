import KSVacuum.EllipticTranslation

/-!
# Pointwise decay and local square decay at the observation center
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open scoped InnerProductSpace ComplexConjugate
variable {k N : ℕ} [NeZero N] {a H δ : ℝ}
variable {e f : Site N} {u r : Site N → ℂ} {w : Site N → ℝ}
variable {R α : ℝ} {z : Site N} {v : Nodes N}
variable {c p B : ℝ}
variable {A D : Nodes N →ₗ[ℂ] Nodes N} {C L : ℝ}
variable {s : ℕ → ℝ} {t : ℝ}
variable {y : Site N} {b : ℂ} {u' : Nodes N}

section
omit [NeZero N]

theorem Pointwise.mono (g : Pointwise v k α H y) (l : H ≤ C) :
    Pointwise v k α C y := fun z => (g z).trans l

theorem Pointwise.add (g : Pointwise v k α H y) (j : Pointwise u' k α C y) :
    Pointwise (v+u') k α (H+C) y := by
  intro z
  rw [PiLp.add_apply]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (exp_pos _).le).trans ?_
  rw [mul_add]
  exact add_le_add (g z) (j z)

theorem Pointwise.sub (g : Pointwise v k α H y) (j : Pointwise u' k α C y) :
    Pointwise (v-u') k α (H+C) y := by
  intro z
  rw [PiLp.sub_apply]
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (exp_pos _).le).trans ?_
  rw [mul_add]
  exact add_le_add (g z) (j z)

theorem Pointwise.smul (g : Pointwise v k α H y) (a : ℂ) :
    Pointwise (a • v) k α (‖a‖*H) y := by
  intro z
  rw [PiLp.smul_apply,norm_smul,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (g z) (norm_nonneg _)

theorem Pointwise.scaled (g : Pointwise v k α H y) (p : 0 ≤ t) :
    Pointwise ((t:ℂ) • v) k α (t*H) y := by
  have a := g.smul (t:ℂ)
  rwa [Complex.norm_real,norm_of_nonneg p] at a

theorem Pointwise.growth (g : Pointwise v k α H y) (p : 0 ≤ α) (z : Site N) :
    Growth v k α (H / exp (profile k α y z)) z := by
  intro x
  rw [div_mul_eq_mul_div,le_div_iff₀ (exp_pos _)]
  calc
    _ ≤ ‖v x‖ * (exp (profile k α z x) * exp (profile k α y x)) :=
      mul_le_mul_of_nonneg_left (weight_shift p k y z x) (norm_nonneg _)
    _ = exp (profile k α y x) * ‖v x‖ * exp (profile k α z x) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (g x) (exp_pos _).le

end

def Local (v : Nodes N) (k : ℕ) (α R H : ℝ) (y : Site N) :=
  ∀ z, exp (profile k α y z) * ‖cut (box k R z) v‖ ≤ H

theorem Local.mono (g : Local v k α R H y) (l : H ≤ C) :
    Local v k α R C y := fun z => (g z).trans l

theorem Local.add (g : Local v k α R H y) (j : Local u' k α R C y) :
    Local (v+u') k α R (H+C) y := by
  intro z
  rw [cut_add]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (exp_pos _).le).trans ?_
  rw [mul_add]
  exact add_le_add (g z) (j z)

theorem Local.sub (g : Local v k α R H y) (j : Local u' k α R C y) :
    Local (v-u') k α R (H+C) y := by
  intro z
  rw [cut_sub]
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (exp_pos _).le).trans ?_
  rw [mul_add]
  exact add_le_add (g z) (j z)

theorem Local.scaled (g : Local v k α R H y) (p : 0 ≤ t) :
    Local ((t:ℂ) • v) k α R (t*H) y := by
  intro z
  change exp _ * ‖restrict _ ((t:ℂ) • v)‖ ≤ _
  rw [map_smul,norm_smul,Complex.norm_real,norm_of_nonneg p,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (g z) p

theorem Rows.local_square {F : ℝ → ℝ} (h : Rows k α C (radial k N F))
    (p : 0 ≤ α) (g : Local v k α R H y) (l : 0 ≤ H) :
    Local (radial k N F v) k α R (C*H) y := by
  intro z
  refine (mul_le_mul_of_nonneg_left (window_action _ _ _ _ _) (exp_pos _).le).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_right (h 0) l)
  rw [mul_sum,sum_mul]
  refine sum_le_sum fun x _ => ?_
  have a := weight_shift p k y z (z+x)
  rw [profile_step] at a
  apply (mul_le_mul_of_nonneg_right a (by positivity)).trans
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left (g (z+x)) (by positivity))

end KSVacuum.Uneven.Slab.Elliptic
