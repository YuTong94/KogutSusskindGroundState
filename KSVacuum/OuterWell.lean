import KSVacuum.Tree
import KSVacuum.WellExpansion

/-!
# Quantitative bound away from the well

A global estimate for the actual based tree frame, including the branch
where a normalization test fails. This gives the exterior barrier without
a small-field or flatness hypothesis.
-/

noncomputable section
open scoped Quaternion
namespace KSVacuum
open Axis Hodge

theorem face_le_magnetic {N : ℕ} (hn : 0 < N) {U : Links} (hu : Unitary U)
    (hp : Periodic N U) (v : Site) :
    ‖plaquette U v - 1‖^2 ≤ magnetic N U := by
  rw [magnetic_eq N hu, ← (plaquette_periodic hp).restrict hn v]
  exact Finset.single_le_sum (f := fun w : Sites N => ‖plaquette U (liftSite w) - 1‖^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ _)

namespace Plan
variable {N M : ℕ} (r : Plan N M) (p : Profile)
  {U : Links}

theorem well_inputs (hn : 0 < N) (hu : Unitary U) (hp : Periodic N U) :
    Curvature U (Real.sqrt (r.potential p 1 U) / N) ∧
    ∀ i, ‖r.period p U i - 1‖ ≤ Real.sqrt (r.potential p 1 U) := by
  have hn' : (0 : ℝ) < N := by exact_mod_cast hn
  have ha := (magnetic_bounds N hu).1
  have hb := (r.pin_bounds p hu.ball).1
  constructor
  · intro v
    rw [le_div_iff₀ hn']
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow, potential]
    nlinarith only [mul_le_mul_of_nonneg_left (face_le_magnetic hn hu hp v)
      (sq_nonneg (N:ℝ)), hb, mul_nonneg (sq_nonneg (N:ℝ)) ha]
  · intro i
    apply Real.le_sqrt_of_sq_le
    rw [potential, pin]
    cases i <;> nlinarith [mul_nonneg (sq_nonneg (N:ℝ)) ha,
      sq_nonneg ‖r.period p U x - 1‖, sq_nonneg ‖r.period p U y - 1‖]

variable {r}

theorem tree_chord (hr : r.Large) (hn : 0 < N) (hu : Unitary U) (hp : Periodic N U)
    (v : Site) (i : Axis) :
    ‖gauge (tree hn U) U v i - 1‖ ≤ 4 * (N:ℝ)^3 * Real.sqrt (r.potential p 1 U) := by
  let w := Real.sqrt (r.potential p 1 U)
  have hn' : (1 : ℝ) ≤ N := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < N := by linarith
  have hw : 0 ≤ w := Real.sqrt_nonneg _
  obtain ⟨hc,hb⟩ := well_inputs r p hn hu hp
  have e := r.period_error hr p hu hc i
  apply (tree_residual hn hu hp hc v i).trans
  have j := (norm_sub_le_norm_sub_add_norm_sub (winding U N i) (r.period p U i) (1:ℍ))
  rw [norm_sub_rev (winding _ _ _) (r.period _ _ _)] at j
  apply (add_le_add le_rfl (add_le_add le_rfl (j.trans (add_le_add e (hb i))))).trans
  calc
    _ = (2 + (N:ℝ) + (N:ℝ)^3) * w := by
      change (N:ℝ) * (w/N) + ((N:ℝ)^2 * (w/N) + ((N:ℝ)^4 * (w/N) + w)) = _
      field_simp
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ hw
      have h := pow_le_pow_right₀ hn' (show 1 ≤ 3 by decide)
      rw [pow_one] at h
      linarith

theorem tree_round (hr : r.Large) (hn : 0 < N) (hu : Unitary U) (hp : Periodic N U)
    (v : Site) (i : Axis) :
    roundDistance (gauge (tree hn U) U v i) ≤
      Real.pi * (4 * (N:ℝ)^3 * Real.sqrt (r.potential p 1 U)) :=
  (chord_round (gauge_unitary (tree_frame hn hu) hu v i)).2.trans
    (mul_le_mul_of_nonneg_left (tree_chord p hr hn hu hp v i) Real.pi_pos.le)

end Plan

def residualSize {N : ℕ} (hn : 0 < N) (U : Links) : ℝ :=
  let T := gauge (tree hn U) U
  siteSum N (fun v => (roundDistance (T v x))^2 + (roundDistance (T v y))^2)

theorem residual_bound {N M : ℕ} {r : Plan N M} (p : Profile) (hr : r.Large)
    (hn : 0 < N) {U : Links} (hu : Unitary U) (hp : Periodic N U) :
    residualSize hn U ≤ 32 * Real.pi^2 * (N:ℝ)^8 * r.potential p 1 U := by
  let T := gauge (tree hn U) U
  let W := r.potential p 1 U
  have hw : 0 ≤ W := (r.potential_bounds p zero_le_one le_rfl hu).1
  let d := Real.pi * (4 * (N:ℝ)^3 * Real.sqrt W)
  have e (v : Site) (i : Axis) : (roundDistance (T v i))^2 ≤ d^2 :=
    pow_le_pow_left₀ (mul_nonneg (by norm_num) (Real.arccos_nonneg _)) (r.tree_round p hr hn hu hp v i) _
  unfold residualSize siteSum
  apply (Finset.sum_le_card_nsmul _ _ (d^2 + d^2)
    (fun v _ => add_le_add (e (liftSite v) x) (e (liftSite v) y))).trans
  simp only [Sites, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_mul, d, mul_pow, Real.sq_sqrt hw]
  unfold W
  exact le_of_eq (by ring)

theorem outer_well (m : ℕ) (hm : 1 < m) (hm' : 36 ≤ m) {N : ℕ} (hn : 0 < N)
    (p : Profile) {U : Links} (hu : Unitary U) (hp : Periodic N U) {s : ℝ}
    (hout : s^2 ≤ residualSize hn U) :
    s^2 / (32 * Real.pi^2 * (N:ℝ)^8) ≤ (Plan.manuscript m hm N).2.potential p 1 U := by
  rw [div_le_iff₀ (by positivity), mul_comm]
  exact hout.trans (residual_bound p (Plan.manuscript_large m hm hm' _) hn hu hp)

end KSVacuum
