import KSVacuum.RectMarginPrices

/-!
# A common spacing independent of the torus volume, parent field and homotopy
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas Metric StarBlock Atlas.ArrayChart
variable {k n m l r N M T : ℕ}
variable (P : Mesh k N M T n m l) (x : Vert N M T) (v : Vert n m l)
variable [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]
variable (V : Edge n m l → GroupQ) (U : Edge N M T → GroupQ)
  (w : Window k) {u y : P.Scalar → ℝ} {δ ε : ℝ}
open Real
variable {α A γ J B z ρ μ E H : ℝ}
variable (hz : 0 < z) (hρ : 0 < ρ) (hμ : 0 < μ) (hE : 0 ≤ E) (bB : 0 < B)
open Weak (η eta_pos)
variable {C a : ℝ}

def marginDepth (w : Window k) (α A γ J B z : ℝ) :=
  max (depthAt w α A γ J B) (logBox (influenceRate w α A γ J B) z+10)

structure Ready (w : Window k) (α A γ J B ρ z : ℝ) : Prop where
  positive : 0 < z
  limit : |z| ≤ zLimit w α A γ J B
  parent : threshold ρ (k*z) ≤ curvatureLimit w α A γ J B/2
  child : threshold ρ z ≤ min w.child (roomBound w (freeRadius w α A γ J B))
  chart : 2*((logBox (influenceRate w α A γ J B) z:ℝ)+10)*threshold ρ (k*z) ≤ cutRadius w α A γ J B
  quadratic : liftBill w α A γ J B * (((logBox (influenceRate w α A γ J B) z:ℝ)+10)*threshold ρ (k*z))^2 ≤
    1/(6*π) * threshold ρ z
  exterior : faceLoss w α A γ J B * Real.exp (-influenceRate w α A γ J B * logBox (influenceRate w α A γ J B) z) ≤ 1/(6*π) * threshold ρ z
  drift : driftCost w α A γ J B * |z| ≤ ballSlope w / 2 * threshold ρ z

attribute [local irreducible] totalCost supplementCost forceLimit tolerance zLimit freeRadius curvatureLimit

theorem spacing_ready (bB : 0 < B) (hρ : 0 < ρ) (t : 0 < influenceRate w α A γ J B) :
    Weak.small fun z => Ready w α A γ J B ρ z := by
  have s := power_small zero_lt_one 1 (z_pos bB w α A γ J)
  have q := parent_small k ρ (half_pos (curvatureLimit_pos bB w α A γ J))
  have r := child_small ρ (lt_min w.child_pos (roomBound_pos w (free_pos bB w α A γ J)))
  have b := box_small k t hρ (cut_pos bB w α A γ J)
  have cost : 0 < 1/(6*π) := by positivity
  have a := square_small k t hρ (liftBill_nonneg w α A γ J B) cost
  have c := box_tail t hρ (faceLoss_nonneg w α A γ J B) cost
  have d := logBox_relative t hρ (driftCost_nonneg w α A γ J B) 0
    (show η < 1 by unfold Weak.η; norm_num) (half_pos (ballSlope_pos w))
  apply (s.and (q.and (r.and (b.and (a.and (c.and d)))))).mono
  rintro z hz _ ⟨l₀,p₀,h₀,y₀,v₀,x₀,d₀⟩
  exact ⟨hz,by simpa only [abs_of_pos hz,rpow_one,one_mul] using l₀,p₀,h₀,y₀,v₀,x₀,
    by simpa only [abs_of_pos hz,rpow_one,pow_zero,mul_one] using d₀⟩

end KSVacuum.Haar.Forest.Rect.Mesh
