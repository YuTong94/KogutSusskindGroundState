import KSVacuum.RectBranchShort

/-!
# Joint force estimates for all six-link Jacobians and exponential volume factors
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas TreeChart TreeChart.Series Hessian Hessian.Coordinates Jets Metric Finset
variable {k n m l r N M T : ℕ}
  {V W : Edge n m l → GroupQ} {X Y : Edge n m l → Color}
  (w : Window k) {ε δ : ℝ}
variable (P : Mesh k N M T n m l) (x : Vert N M T)
  [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]
  {d : ℕ} {α C J R : ℝ}
  (q : Bounds w (r+1) C)
  {u : P.Scalar → ℝ} (b : Curvature V (w.parent/2)) (h : ‖u‖ ≤ w.core)
  (g : ‖X‖ ≤ w.parentRadius)

open ArrayChart Uneven.Slab.Elliptic.Exhaustion.Energy.Flow
variable {g₀ f : Uneven.AxisMap d} {c γ K σ z A₀ : ℝ}
  {D : Responses g₀ f c} {H : Entries} (s : Series.Admissible H α A₀) (p : 0 < α)
  (a : Assignment D γ J K) (lγ : 0 < γ)

include q h

theorem joint_single (e : P.Residual) :
    At (r+1) ((X,u) : P.Joint) (fun y => singleLog (P.bundle y.2 e)) ((r+1).factorial*C) 1 := by
  let f : P.Joint →L[ℝ] Color :=
    (ContinuousLinearMap.proj e).comp (P.bundle.comp (ContinuousLinearMap.snd ℝ _ _))
  have t : ‖f‖ ≤ 1 := f.opNorm_le_bound zero_le_one fun z => by
    rw [one_mul]
    exact (norm_le_pi_norm (P.bundle z.2) e).trans
      ((P.bundle_norm z.2).trans_le (norm_snd_le z))
  have v := P.component_core w h e
  exact q.density.compose (at_linear f t (v.trans (min_le_left _ _)))
    (by rw [mem_closedBall,dist_zero_right]; exact v.trans (min_le_right _ _))

include p in
theorem single_force_bound :
    ForceCost r (∑ e, P.inParentChart V (fun _ u => singleLog (P.bundle u e))) (X,u)
      (shortCost α ((r+1).factorial*C) (3*cellCost k α)) := by
  have t (e) := P.joint_single w (X := X) q h e
  have l := zero_le_one.trans q.density.large
  exact P.force_short w p (P.single_short q) (fun e => (t e).smooth)
    (fun e => by
      have d := (t e).bound _ le_rfl
      rw [one_pow,mul_one] at d
      exact d)
    (by positivity) (mul_nonneg (by norm_num) (mul_nonneg (by positivity)
      (Hessian.price_nonneg (by norm_num) (by positivity) _))) (P.free_sum p)

include b g in
theorem joint_star (s : P.Star) :
    At (r+1) ((X,u) : P.Joint)
      (fun t => starLog w (P.parameters s (shiftedParent V t.1) (P.bundle t.2)))
      ((r+1).factorial*C) (parameterRate k (prefactor (r+1) C)) :=
  star_rate P (B := fun t : P.Joint => shiftedParent V t.1) (y := fun t => P.bundle t.2)
    (P.joint_parent w q g) (P.joint_free w q h) s w q ⟨shifted_ok w b g,P.in_cube w h⟩

include b g p in
theorem star_force_bound :
    ForceCost r (∑ s, P.inParentChart V (fun V u => starLog w (P.parameters s V (P.bundle u))))
      (X,u) (shortCost α (logCost k (r+1) C) (Hessian.price 8 (2*α) 3)) := by
  have t (s) := P.joint_star w q b h g s
  have l := zero_le_one.trans q.log.large
  have e := parameter_nonneg k (prefactor_pos (r+1) C).le
  exact P.force_short w p (P.star_short q) (fun s => (t s).smooth) (fun s => (t s).bound _ le_rfl)
    (by unfold logCost; positivity) (Hessian.price_nonneg (by norm_num) (by positivity) _)
    (P.star_sum p)

end KSVacuum.Haar.Forest.Rect.Mesh
