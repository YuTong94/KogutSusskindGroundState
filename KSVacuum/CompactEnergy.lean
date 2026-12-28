import KSVacuum.ClosedEnergy

/-!
# Compactness of norm-bounded energy sublevels

The omitted energy grows with the cutoff. Hence all states in the
sublevel can be approximated to a prescribed tolerance in the same
finite-dimensional ball.
-/

noncomputable section
open Metric Set
open scoped InnerProductSpace
namespace KSVacuum.Physical.Poly
open Haar Test
attribute [local instance] complete

variable {N m n : ℕ} {hn : 0 < N} {hm : 1 < m} {j : Sector} {r R x u : ℝ}

theorem electric_control (hm : 1 < m) (hx : 0 < x) (hu : 0 ≤ u) (v : States hn j) :
    x/2 * casimir v ≤ form hn hm j x u v := by
  rw [form_eq]
  exact le_add_of_nonneg_right (multiplier_positive _ _ hx hu _)

theorem residual_control (hm : 1 < m) (hx : 0 < x) (hu : 0 ≤ u) (n : ℕ) (v : States hn j) :
    x/2 * weight (n+1) * ‖v.val - proj N n v.val‖^2 ≤ form hn hm j x u v := by
  apply le_trans _ (electric_control hm hx hu v)
  erw [mul_assoc,proj,projected n (asFull v)]
  exact mul_le_mul_of_nonneg_left (estimate n (asFull v)) (half_pos hx).le

theorem enough_modes {δ : ℝ} (hx : 0 < x) (hδ : 0 < δ) (r : ℝ) :
    ∃ n : ℕ, r < x/2 * weight (n+1) * δ^2 := by
  obtain ⟨n,h⟩ := exists_nat_gt (r / (x/4*δ^2))
  rw [div_lt_iff₀ (by positivity)] at h
  have e : (n:ℝ)/2 ≤ weight (n+1) := by
    unfold weight
    push_cast
    nlinarith [(Nat.cast_nonneg (α := ℝ) n)]
  have k := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e hx.le) (sq_nonneg δ)
  exact ⟨n,h.trans_le (by linarith only [k])⟩

theorem approximations (hn : 0 < N) (hm : 1 < m) (j : Sector) (hx : 0 < x) (hu : 0 ≤ u)
    (r : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ n : ℕ, ∀ v ∈ sublevel hn hm j x u r, dist v (proj N n v) < δ := by
  obtain ⟨n,h⟩ := enough_modes hx hδ r
  refine ⟨n,?_⟩
  rintro _ ⟨v,rfl,hv⟩
  rw [dist_eq_norm]
  by_contra! h'
  have h₁ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ.le h' 2)
    (mul_nonneg (half_pos hx).le (weight_nonneg (n+1)))
  exact (h.not_ge (h₁.trans ((residual_control hm hx hu n v).trans hv)))

theorem compact_energy (hn : 0 < N) (hm : 1 < m) (j : Sector) (hx : 0 < x) (hu : 0 ≤ u)
    (r R : ℝ) : IsCompact (sublevel hn hm j x u r ∩ closedBall 0 R) := by
  rw [isCompact_iff_totallyBounded_isComplete]
  refine ⟨?_,((sublevel_closed hn hm j hx u r).inter isClosed_closedBall).isComplete⟩
  rw [Metric.totallyBounded_iff]
  intro ε hε
  obtain ⟨n,h⟩ := approximations hn hm j hx hu r (half_pos hε)
  let : ProperSpace (space N n) := FiniteDimensional.proper ℂ _
  have b := (isCompact_closedBall (0 : space N n) R).image continuous_subtypeVal
  obtain ⟨t,ht,cov⟩ := Metric.totallyBounded_iff.mp b.totallyBounded _ (half_pos hε)
  refine ⟨t,ht,?_⟩
  rintro v ⟨hv,hr⟩
  have p : proj N n v ∈ Subtype.val '' closedBall (0 : space N n) R := by
    refine ⟨(space N n).orthogonalProjectionOnto v,?_,rfl⟩
    rw [mem_closedBall,dist_zero_right] at hr ⊢
    exact ((space N n).norm_orthogonalProjectionOnto_apply_le v).trans hr
  obtain ⟨w,hw⟩ := Set.mem_iUnion.mp (cov p)
  obtain ⟨htw,hw'⟩ := Set.mem_iUnion.mp hw
  apply Set.mem_iUnion.mpr
  refine ⟨w,Set.mem_iUnion.mpr ⟨htw,?_⟩⟩
  exact mem_ball.mpr ((dist_triangle v (proj N n v) w).trans_lt
    ((add_lt_add (h v hv) (mem_ball.mp hw')).trans_eq (add_halves ε)))

end KSVacuum.Physical.Poly
