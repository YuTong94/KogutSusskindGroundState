import KSVacuum.VarianceSymmetryWeak
import KSVacuum.VarianceSymmetryMild
import KSVacuum.RectMarginPrices

/-!
# Choosing the parent tree radius before the lattice and gauge field
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas StarBlock TreeChart
open Uneven.Slab.Elliptic.Exhaustion hiding origin
variable {k n m l : ℕ} {μ ρ R z α A γ J B : ℝ} (w : Window k)

def treeDepth (μ z : ℝ) := logBox μ z + 10

structure TaylorReady (w : Window k) (α A γ J B μ ρ R z : ℝ) : Prop where
  positive : 0 < z
  small : z ≤ 1
  scale : windowAngle k μ ρ (2*Rect.logCost) 1 z ≤ z^((46:ℝ)/100)
  room : windowAngle k μ ρ (2*Rect.logCost) 1 z < R
  parent : threshold ρ (k*z) ≤ curvatureLimit w α A γ J B / 2
  chart : 2*(treeDepth μ z:ℝ)*threshold ρ (k*z) ≤ cutRadius w α A γ J B

attribute [local irreducible] totalCost supplementCost forceLimit tolerance curvatureLimit

theorem taylor_ready (hμ : 0 < μ) (hρ : 0 < ρ) (hR : 0 < R) (bB : 0 < B)
    (α A γ J : ℝ) :
    Weak.small fun z => TaylorReady w α A γ J B μ ρ R z := by
  have a := windowAngle_small hμ hρ (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) logCost_pos.le) k 1
  have b := power_small (by norm_num : (0:ℝ) < 46/100) 1 (half_pos hR)
  have c := parent_small k ρ (half_pos (curvatureLimit_pos bB w α A γ J))
  have d := box_small k hμ hρ (cut_pos bB w α A γ J)
  apply (a.and (b.and (c.and d))).mono
  rintro z hz hz' ⟨s,u,v,t⟩
  rw [one_mul] at u
  refine ⟨hz,hz'.le,s,s.trans_lt (u.trans_lt (half_lt_self hR)),v,?_⟩
  simpa only [treeDepth,Nat.cast_add,Nat.cast_ofNat] using t

variable [NeZero n] [NeZero m] [NeZero l]
  (V : Edge n m l → GroupQ) (v : Energy.Lattice)

theorem treeDepth_angle (b : Curvature V (threshold ρ (k*z)))
    (fit : FitsWindow n m l (treeDepth μ z)) :
    ‖boxAngles n m l v (treeDepth μ z) V‖ ≤ windowAngle k μ ρ (2*Rect.logCost) 1 z := by
  refine (boxAngles_norm v V fit b).trans_eq ?_
  rw [treeDepth,Nat.cast_add,Nat.cast_ofNat,windowAngle]
  ring

end KSVacuum.Haar.Forest.Rect.Mesh
