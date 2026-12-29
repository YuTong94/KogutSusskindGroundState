import KSVacuum.RootedJetReconstruction

/-!
# Exponential smallness of the part omitted in a finite intermediate tree box
-/

noncomputable section
open Filter Topology MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace ENNReal
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas TreeChart TreeChart.Series Linearized Real Finset
open Uneven.Slab.Elliptic.Exhaustion hiding origin project
open Energy.Flow hiding tip
variable {n m l R d : ℕ} [NeZero n] [NeZero m] [NeZero l]
  (v : Energy.Lattice) (A : Edge n m l → ℍ) (x : Vert n m l) (e : Edge n m l)
  (i j : Fin 3) (a : Index) (s : Linearized.Skew A) (fit : FitsWindow n m l R)
variable {μ D : ℝ} (p : 0 < μ) (h : ‖A‖ ≤ D)

theorem centred_bound (u : Near d x e.1) :
    ‖centredField x A e‖ ≤ 14 * ‖A‖ * ((d:ℝ)+1) := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro j
  rw [centred_apply]
  have f := (colour_bound (A e) j).trans
    (mul_le_mul_of_nonneg_left (norm_le_pi_norm A e) (by norm_num))
  have t (w : Vert n m l) (y : Near (d+1) x w) :=
    (colour_bound (potential x (relative x w) A) j).trans
      (mul_le_mul_of_nonneg_left (Jets.tree_potential A x (relative_short x w y)) (by norm_num))
  apply (norm_sub_le ..).trans
  apply (add_le_add f ((norm_sub_le ..).trans (add_le_add
    (t _ (u.trans (near_tip e))) (t _ (u.mono (Nat.le_succ d)))))).trans
  push_cast
  linarith only [norm_nonneg A,mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (norm_nonneg A)]

def truncationPrice (μ D : ℝ) := 14 * D * Jets.moment 1 (μ/2)

theorem truncation_nonneg (p : 0 < μ) (e : 0 ≤ D) : 0 ≤ truncationPrice μ D := by
  unfold truncationPrice Jets.moment
  positivity

include p h in
theorem centred_growth (u : Near d x e.1) (a : R ≤ d) :
    ‖centredField x A e‖ ≤ truncationPrice μ D * exp (-(μ/2)*R) * exp μ * exp (8*μ/2/2/2*d) := by
  have f := Jets.power_bound (half_pos p) 1 d (Nat.cast_nonneg _)
  rw [pow_one] at f
  have d₀ := (norm_nonneg _).trans h
  apply (centred_bound A x e u).trans
  apply (mul_le_mul (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 14))
    f (by positivity) (by positivity)).trans
  rw [truncationPrice,← mul_assoc, mul_assoc _ (exp (-(μ/2)*R)) _,← exp_add,
    mul_assoc _ (exp _) _,← exp_add]
  apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (truncation_nonneg p d₀)
  linarith only [p,mul_le_mul_of_nonneg_left (Nat.cast_le.mpr a : (R:ℝ) ≤ d) p.le]

include fit p h s in
theorem reconstruction_error :
    Growing (project n m l v) (8*μ) (truncationPrice μ D * exp (-(μ/2)*R) * exp μ)
      (centredField (project n m l v) A - reconstructed v R A) := by
  intro e d b
  rw [Pi.sub_apply]
  by_cases f : inWindow (project n m l v) R e
  · rw [reconstructed_inside v A e s fit f,sub_self,norm_zero]
    have := truncation_nonneg p ((norm_nonneg _).trans h)
    positivity
  rw [reconstructed_outside v A e f,sub_zero]
  apply centred_growth _ _ _ p h b
  exact le_of_not_gt fun a =>
    f ⟨b.mono a.le,(b.trans (near_tip e)).mono (by omega)⟩

end KSVacuum.Haar.Forest.Rect.Mesh
