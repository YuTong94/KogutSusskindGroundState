import KSVacuum.GaussianRing
import KSVacuum.WeakGap

/-!
# Direct comparison at a common Gaussian mesh

At the short time the upper bound needs only the full-strength
comparison. At the long time the half strength controls the physical
refinement loss. There is no refinement of the Gaussian integral.
-/

noncomputable section
open Real
namespace KSVacuum.Weak
open Oscillator
variable {N m n : ℕ} {q : Threshold} {δ t L B A : ℝ} {S : HeatSpectrum}

def tiltCost (q : Threshold) (m : ℕ) := 2*(q.T+1)*groundCost m + 1

def meshCost (q : Threshold) (m : ℕ) :=
  1+96*m+2*gradientCost m*(tiltCost q m + 1)+2*(q.T+1)

theorem tiltCost_pos (q : Threshold) (m : ℕ) : 0 < tiltCost q m := by
  have h := groundCost_nonneg m
  have k := zero_lt_one.trans_le q.pos
  unfold tiltCost
  positivity

theorem meshCost_pos (q : Threshold) (m : ℕ) : 0 < meshCost q m := by
  have h := tiltCost_pos q m
  have a := gradientCost_nonneg m
  have k := zero_lt_one.trans_le q.pos
  unfold meshCost
  positivity

structure MeshReady (q : Threshold) (m : ℕ) (δ : ℝ) : Prop where
  positive : 0 < δ
  fine : Mesh.Fine m δ
  upper : q.rounded δ ≤ q.T + 1
  cost : Rings.physicalBudget (2*q.rounded δ) δ (gradientCost m) (tiltCost q m) 1 ≤ 1/20

theorem mesh_ready {c : ℝ} (q : Threshold) (m : ℕ) (hc : 0 < c) :
    small (fun x => ∀ b, 0 < b → b ≤ x/R x^2 → MeshReady q m (c*b/x)) := by
  apply (log_large (1+32*c+2*c*meshCost q m)).mono
  intro x hx _ e b hb h
  let δ := c*b/x
  have hd : 0 < δ := by unfold δ; positivity
  have k := meshCost_pos q m
  have hR := (le_max_left _ _).trans e
  have kR := (le_max_right _ _).trans e
  have d : δ*R x^2 ≤ c := by
    have r := (le_div_iff₀ (by nlinarith : 0 < R x^2)).mp h
    unfold δ
    rw [div_mul_eq_mul_div,div_le_iff₀ hx,mul_assoc]
    exact mul_le_mul_of_nonneg_left r hc.le
  have a : 32*δ ≤ 1 := by
    apply le_of_mul_le_mul_right _ (by nlinarith : 0 < R x^2)
    linarith only [d,kR,mul_pos hc k,le_self_pow₀ hR (by decide : 2 ≠ 0)]
  have u : q.rounded δ ≤ q.T + 1 := by linarith [(q.time_bounds hd).2]
  have v : 2*δ*meshCost q m ≤ 1 := by
    apply le_of_mul_le_mul_right _ (by nlinarith : 0 < R x^2)
    linarith only [mul_le_mul_of_nonneg_right d k.le,kR,hc,le_self_pow₀ hR (by decide : 2 ≠ 0)]
  have l := mul_le_mul_of_nonneg_right (show δ^2 ≤ δ by nlinarith) k.le
  have j : δ^2*meshCost q m ≤ 1/2 := by linarith
  have q₁ : 0 ≤ 2*(q.T+1) := by linarith [q.pos]
  have q₂ : 0 ≤ 2*gradientCost m*(tiltCost q m+1) := by
    have := gradientCost_nonneg m
    have := tiltCost_pos q m
    positivity
  refine ⟨hd,⟨by change δ ≤ 1; linarith,?_⟩,u,?_⟩
  · change 96*(m:ℝ)*δ^2 ≤ 1
    unfold meshCost at j
    linarith only [j,sq_nonneg δ,mul_nonneg (sq_nonneg δ) q₁,mul_nonneg (sq_nonneg δ) q₂]
  · change Rings.physicalBudget (2*q.rounded δ) δ _ _ 1 ≤ _
    unfold Rings.physicalBudget
    unfold meshCost at j
    linarith only [j,sq_nonneg δ,mul_nonneg (sq_nonneg δ) (Nat.cast_nonneg (α := ℝ) m),
      mul_le_mul_of_nonneg_left u (sq_nonneg δ)]

theorem mesh_ratio (h : MeshReady q m δ)
    (ht : S.logZ (q.rounded δ) ≤ q.rounded δ*B + log (11/10) + 1/100)
    (hk : 2*q.rounded δ*B - log (11/10) - 1/100 - 1/20 ≤ S.logZ (2*q.rounded δ)) :
    gapBound q ≤ S.gap := by
  have u := zero_lt_one.trans_le (q.pos.trans (q.time_bounds h.positive).1)
  apply (div_le_div_of_nonneg_left (log_pos (by norm_num : (1:ℝ) < 2)).le u h.upper).trans
  apply S.gap_of_small_ratio u
  have e : S.defect (q.rounded δ) ≤ 3*log (11/10) + 2/25 := by
    unfold HeatSpectrum.defect
    linarith only [ht,hk]
  refine (exp_le_exp.mpr e).trans ?_
  rw [exp_add,show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,exp_natCast_mul,exp_log (by norm_num)]
  linarith [exp_bound_div_one_sub_of_interval (by norm_num : (0:ℝ) ≤ 2/25) (by norm_num)]

end KSVacuum.Weak
