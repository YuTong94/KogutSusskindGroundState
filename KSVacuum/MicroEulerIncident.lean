import KSVacuum.MicroEulerAmbient

/-!
# Uniform real bounds for the radial coefficient and adjacent plaquettes
-/

noncomputable section
open Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler

open scoped Quaternion RealInnerProductSpace
open PW.Micro
variable {N M : ℕ} [NeZero N] [NeZero M]

variable {u v : RealField N M} {s : Charges N M} {r D : ℝ} (h : ‖u‖ ≤ 2)
include h

theorem edge_norm (e : SpatialEdge N M) : ‖u e‖ ≤ 2 := (norm_le_pi_norm _ _).trans h

omit h [NeZero N] [NeZero M] in
theorem triple_norm {a b c : ℍ} (x : ‖a‖ ≤ 2) (y : ‖b‖ ≤ 2) (z : ‖c‖ ≤ 2) :
    ‖a*b*c‖ ≤ 8 := by
  rw [norm_mul,norm_mul]
  exact (mul_le_mul (mul_le_mul x y (norm_nonneg _) (by norm_num)) z (norm_nonneg _)
    (by norm_num)).trans_eq (by norm_num)

theorem upper_bound (x : SpatialSite N M) (i : Axis) : ‖upperQ u x i‖ ≤ 8 := by
  apply triple_norm (edge_norm h _) (edge_norm h _)
  rw [norm_star]
  exact edge_norm h _

theorem lower_bound (x : SpatialSite N M) (i : Axis) : ‖lowerQ u x i‖ ≤ 8 := by
  apply triple_norm _ (edge_norm h _) (edge_norm h _)
  rw [norm_star]
  exact edge_norm h _

theorem incident_bound (b : ‖s‖ ≤ r^2) (e : SpatialEdge N M) :
    ‖incident s u e‖ ≤ 16*r^2 := by
  unfold incident
  dsimp only
  refine (norm_add_le ..).trans ?_
  rw [norm_smul,norm_smul]
  have m (x : SpatialSite N M) : ‖s x‖ ≤ r^2 := (norm_le_pi_norm _ _).trans b
  exact (add_le_add (mul_le_mul (m _) (upper_bound h _ _) (norm_nonneg _) (sq_nonneg _))
    (mul_le_mul (m _) (lower_bound h _ _) (norm_nonneg _) (sq_nonneg _))).trans_eq (by ring)

theorem radial_bound (b : ‖s‖ ≤ r^2) (c : ‖v‖ ≤ D) (e : SpatialEdge N M) :
    |radial s u v e| ≤ 32*r^2 + D^2 := by
  have l := (abs_real_inner_le_norm (incident s u e) (u e)).trans
    (mul_le_mul (incident_bound h b e) (edge_norm h e) (norm_nonneg _) (by positivity))
  have k : ‖v e‖ ≤ D := (norm_le_pi_norm _ _).trans c
  refine (abs_sub ..).trans (add_le_add (l.trans_eq (by ring)) ?_)
  rw [real_inner_self_eq_norm_sq,abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) k 2

end KSVacuum.Physical.MicroEuler
