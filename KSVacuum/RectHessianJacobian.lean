import KSVacuum.RectHessianShortSum

/-!
# The two kinds of log Jacobian factors and their site counts
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas
variable {k n m l r N M T : ℕ}
variable (P : Mesh k N M T n m l) (x : Vert N M T) (v : Vert n m l)
variable [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]
open Hessian Cube.Matrix Finset
open TreeChart TreeChart.Series Hessian.Coordinates Atlas.ArrayChart Metric Jets
variable {w : Window k} {α C J R B β : ℝ}
  {V W : Edge n m l → GroupQ} {u : P.Scalar → ℝ}
  {F H : (Edge n m l → GroupQ) → (P.Scalar → ℝ) → ℝ}
variable (q : Bounds w r C) (p : 0 < α)

def logCost (k r : ℕ) (C : ℝ) := r.factorial * C * parameterRate k (prefactor r C)^r

include q in
theorem star_short (s : P.Star) :
    P.Short s.val w r (logCost k r C)
      (fun V u => starLog w (P.parameters s V (P.bundle u))) := by
  have l := q.log.large
  have h := parameter_nonneg k (prefactor_pos r C).le
  have : 0 ≤ C := by linarith
  refine ⟨by unfold logCost; positivity,fun b t => (P.star_log_rate w q b t s).smooth,
    fun b t => (P.star_log_rate w q b t s).bound r le_rfl,?_⟩
  intro V W y z a b
  rw [P.parameters_local s a b]

include q in
theorem single_short (e : P.Residual) :
    P.Short (P.address e) w r (r.factorial*C)
      (fun _ u => singleLog (P.bundle u e)) := by
  have a := q.density.large
  have : 0 ≤ C := by linarith
  refine ⟨by positivity,fun _ h => (P.single_rate w q h e).smooth,
    fun _ h => ?_,?_⟩
  · simpa only [one_pow,mul_one] using (P.single_rate w q h e).bound r le_rfl
  intro V W y z _ b
  rw [b e (.refl _)]

include p

theorem star_sum (i : P.Scalar) :
    ∑ s : P.Star, Real.exp (-α*P.siteDist s.val i) ≤ price 8 (2*α) 3 := by
  have e := (Grid.torus_volume n m l).growth.shell (by norm_num) (show 0 < 2*α by positivity)
    (P.location i)
  rw [mul_div_cancel_left₀ _ (show (2:ℝ) ≠ 0 by norm_num)] at e
  refine le_trans (sum_le_sum_of_injOn Subtype.val Subtype.val_injective.injOn
    (subset_univ _) ?_ (fun _ _ _ => (Real.exp_pos _).le)) e
  intro s _
  rw [siteDist,Grid.d,Grid.sym]

theorem free_sum (i : P.Scalar) :
    ∑ e : P.Residual, Real.exp (-α*P.siteDist (P.address e) i) ≤ 3 * cellCost k α := by
  let f : P.Residual → Edge N M T := fun e => e.val.val
  have t : Function.Injective f := fun _ _ e => Subtype.ext (Subtype.ext e)
  refine (sum_le_sum_of_injOn (g := fun e : Edge N M T =>
    Real.exp (-α*P.siteDist (P.parentCell e.1) i)) (t := univ)
    f t.injOn (subset_univ _) (fun _ _ => le_rfl) (fun _ _ _ => by positivity)).trans ?_
  rw [Fintype.sum_prod_type]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum]
  simpa only [Nat.cast_ofNat] using mul_le_mul_of_nonneg_left (P.root_sum p i)
    (show (0:ℝ) ≤ 3 by norm_num)

end KSVacuum.Haar.Forest.Rect.Mesh
