import KSVacuum.RectTreeGrowth
import KSVacuum.EllipticCoverEnergyFlowDominated

/-!
# A radius times curvature bound for each colour of the lifted tree variable
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.TreeChart

open Atlas Linearized Multiplicative
variable {k n m l r N M T : ℕ}
  (x : Vert N M T) (z : Fin 3 → ℤ) (i : Fin 3)
  {U : ℝ → Edge N M T → GroupQ} {A : Edge N M T → ℍ}
  (h : Tangent U A)
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow
open Energy (Lattice)
variable (v u : Energy.Lattice) (e : Index) (a : Fin 3)
variable [NeZero N] [NeZero M] [NeZero T]
variable {g f : Uneven.AxisMap k} {c γ J K B δ : ℝ} {D : Responses g f c}

theorem box_self : InBox z (length z) := by
  intro j
  unfold length
  rcases show j = 0 ∨ j = 1 ∨ j = 2 by omega with rfl|rfl|rfl <;> omega

theorem length_dist :
    (length (displace v (origin e)):ℝ) ≤ 2 * rootDist v e := by
  simp only [rootDist,radius,origin,displace,length,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val]
  norm_cast
  omega

omit [NeZero N] [NeZero M] [NeZero T] in
theorem datum_bound {V : Edge N M T → GroupQ} (h : Curvature V δ) :
    ‖datum v V a e‖ ≤ logCost * (4 * rootDist v e * δ) := by
  rw [datum,Complex.norm_real]
  refine (norm_le_pi_norm _ _).trans ?_
  refine (path _ _ _ _ (box_self _) (fun y _ i j => h.face y i j) h.nonneg).trans ?_
  apply mul_le_mul_of_nonneg_left _ logCost_pos.le
  apply mul_le_mul_of_nonneg_right _ h.nonneg
  linarith only [length_dist v e]

include h in
theorem eventually_small :
    ∀ᶠ t : ℝ in 𝓝[≠] 0, Curvature (U t) (4 * ((‖A‖ + 1) * |t|)) := by
  have u : ∀ᶠ t : ℝ in 𝓝[≠] 0, ∀ e, dist (U t e) 1 ≤ (‖A‖+1) * |t| := by
    apply eventually_all.mpr
    intro e
    have p := (h.rate e).tendsto_slope_zero.norm
    have q : ‖A e‖ < ‖A‖+1 := (norm_le_pi_norm A _).trans_lt (lt_add_one _)
    filter_upwards [self_mem_nhdsWithin,p.eventually (gt_mem_nhds q)] with t ht b
    have w : t ≠ 0 := ht
    simp only [zero_add,h.at_zero,Pi.one_apply,norm_smul,Real.norm_eq_abs,abs_inv] at b
    rw [dist_repr]
    rw [mul_comm _ |t|]
    exact ((inv_mul_lt_iff₀ (abs_pos.mpr w)).mp b).le
  filter_upwards [u] with t ht
  simpa only [zero_add] using (Mesh.trivial N M T).perturb
    (show 0 ≤ (‖A‖+1) * |t| by positivity) (W := U t) ht

end KSVacuum.Haar.Forest.Rect.TreeChart
