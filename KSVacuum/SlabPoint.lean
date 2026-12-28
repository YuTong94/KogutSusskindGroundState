import KSVacuum.SlabPulse

/-!
# Exponential bounds at fine and coarse observation sites
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab

open scoped InnerProductSpace ComplexConjugate
open LinearMap
variable {k m N : ℕ} [NeZero m] [NeZero N] {g f : AxisMap k}
variable {D : ℂ} {B c t ε δ : ℝ} (h : g.Regular m N) (p' : f.Regular m N)
  (a : Parameters D c t B)
variable {T : ℕ} {i j : Link m}

def spatialExponent (B : ℝ) := spatialRate B/2
def jointExponent (B : ℝ) := min (spatialExponent B) (timeRate B)

theorem joint_positive (p : 0 < B) : 0 < jointExponent B :=
  lt_min (half_pos (spatialRate_pos p)) (timeRate_pos B)

def travel (i : Link m) (x : ZMod m × ZMod m) (d : Fin T) :=
  (PlaneGrid m).d i.2 x + timeDistance d

omit [NeZero m] in
theorem travel_nonneg (i : Link m) (x : ZMod m × ZMod m) (d : Fin T) :
    0 ≤ travel i x d := add_nonneg ((PlaneGrid m).nonneg _ _) (Nat.cast_nonneg _)

include h p' in
theorem travel_lower (hp : 0 < B) (i : Link m) (x : ZMod m × ZMod m) (d : Fin T) :
    jointExponent B * travel i x d ≤
      coarseProfile g f (spatialExponent B) (anchor g f N i.2) x + timeRate B * timeDistance d := by
  rw [travel,mul_add]
  apply add_le_add
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) ((PlaneGrid m).nonneg i.2 x)).trans
      (coarse_profile_lower h p' (half_pos (spatialRate_pos hp)).le i.2 x)
  exact mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _)

variable (hc : 0 < c) (e : scale c ≤ B)

theorem link_bound (i j : Link m) (σ : ℝ) (d : Fin T) :
    ‖(columnResponse h p' hc e i σ d).2.1 j‖ ≤
      jointBound B * exp (-(jointExponent B * travel i j.2 d)) := by
  let u := columnResponse h p' hc e i σ d
  let w := weights g f (spatialExponent B) (anchor g f N i.2) m
  have b := (norm_fst_le (w.up u).2).trans ((norm_snd_le (w.up u)).trans
    (columnResponse_norm h p' hc e i σ d))
  have r := travel_lower h p' ((scale_pos hc).trans_le e) i j.2 d
  apply le_trans _ (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg r)) (joint_nonneg B))
  apply point_weighted (norm_nonneg _) le_rfl
  rw [← neg_mul]
  exact (weighted_point (fun j : Link m => coarseProfile g f (spatialExponent B)
    (anchor g f N i.2) j.2) u.2.1 j).trans b

theorem scalar_bound (i : Link m) (x : ZMod m × ZMod m) (σ : ℝ) (d : Fin T) :
    ‖(columnResponse h p' hc e i σ d).2.2 x‖ ≤
      jointBound B * exp (-(jointExponent B * travel i x d)) := by
  let u := columnResponse h p' hc e i σ d
  let w := weights g f (spatialExponent B) (anchor g f N i.2) m
  have b := (norm_snd_le (w.up u).2).trans ((norm_snd_le (w.up u)).trans
    (columnResponse_norm h p' hc e i σ d))
  have r := travel_lower h p' ((scale_pos hc).trans_le e) i x d
  apply le_trans _ (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg r)) (joint_nonneg B))
  apply point_weighted (norm_nonneg _) le_rfl
  rw [← neg_mul]
  exact (weighted_point (coarseProfile g f (spatialExponent B) (anchor g f N i.2))
    u.2.2 x).trans b

theorem fine_bound (i : Link m) (j : Link N) (σ : ℝ) (d : Fin T) :
    ‖(columnResponse h p' hc e i σ d).1 j‖ ≤
      jointBound B * exp (-(profile k (spatialExponent B) (anchor g f N i.2) j.2 +
        timeRate B * timeDistance d)) := by
  let u := columnResponse h p' hc e i σ d
  let w := weights g f (spatialExponent B) (anchor g f N i.2) m
  have b := (norm_fst_le (w.up u)).trans (columnResponse_norm h p' hc e i σ d)
  apply point_weighted (norm_nonneg _) le_rfl
  rw [← neg_mul]
  exact (weighted_point (fun j : Link N => profile k (spatialExponent B)
    (anchor g f N i.2) j.2) u.1 j).trans b

end KSVacuum.Uneven.Slab
