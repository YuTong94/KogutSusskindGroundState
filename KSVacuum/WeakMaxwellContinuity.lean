import KSVacuum.WeakMaxwellSkew
import KSVacuum.WeakMaxwellEnergy
import Mathlib.Topology.Algebra.Group.ZPow

/-!
# Continuity in both the closing rotation and the finite fields on either circle
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.TreeChart.Twisted

open Oscillator.Colour
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow
variable {k N M T n m l : ℕ}
variable {d X Y : ℕ} {g f : Uneven.AxisMap d} {c γ J K B β : ℝ} {D : Responses g f c}

theorem unfolded_cont (e : Index) :
    Continuous (fun t : GroupQ × (Edge N M T → ℍ) => unfoldField t.1 t.2 e) := by
  have u : Continuous (fun t : GroupQ × (Edge N M T → ℍ) => reprQ (sheet T t.1 e.1)) :=
    (show Continuous reprQ from continuous_subtypeVal).comp
      ((continuous_zpow (e.1/(T:ℤ))).comp continuous_fst)
  have b : Continuous (fun t : GroupQ × (Edge N M T → ℍ) => periodize t.2 e) :=
    (continuous_apply _).comp continuous_snd
  exact (u.mul b).mul u.star

theorem read_cont (P : Mesh k N M T n m l) :
    Continuous (fun t : GroupQ × (Edge N M T → ℍ) => read P t.1 t.2) := by
  refine continuous_pi fun e => ?_
  simp only [read,restrictField,← coverMap_apply]
  exact (coverMap P _).continuous.comp (continuous_pi unfolded_cont)

variable [NeZero N] [NeZero M] [NeZero T]
variable (s : Assignment D γ J K) (p : 0 < γ)
include s p

theorem bill_cont (x : Vert N M T) :
    Continuous (fun t : GroupQ × (Edge N M T → ℍ) => bill D t.1 t.2 x) := by
  unfold bill charge
  refine continuous_finsetSum _ fun a _ => continuous_iff_continuousAt.2 fun y => ?_
  let d := fun t : GroupQ × (Edge N M T → ℍ) => component (unfoldField t.1 t.2) a
  have h (i : Index) : Continuous (fun t => d t i) := by
    simp only [d,component_coord]
    exact Complex.continuous_ofReal.comp
      (continuous_const.mul ((coord a).continuous.comp (unfolded_cont i)))
  have m : ∀ᶠ t in 𝓝 y, ∀ i, ‖d t i‖ ≤ 2*(‖y.2‖+1)*exp (γ/2*rootDist (root x) i) := by
    have v : ∀ᶠ t in 𝓝 y, ‖t.2‖ < ‖y.2‖ + 1 :=
      (continuous_snd.norm.tendsto y).eventually (gt_mem_nhds (by linarith))
    filter_upwards [v] with t ht i
    rw [show d t i = _ from component_coord _ _ _,Complex.norm_real,norm_mul,
      Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    refine le_trans ?_ (le_mul_of_one_le_right (by positivity)
      (Real.one_le_exp (mul_nonneg (half_pos p).le (root_nonneg _ _))))
    exact mul_le_mul_of_nonneg_left
      ((coord_bound _ _).trans ((unfold_norm _ _ _).trans ht.le)) (by norm_num)
  exact ((s.weight (root x)).pair_tendsto (b := d) p (A := 2*(‖y.2‖+1))
    (by positivity) (fun i => (h i).tendsto y) m).re

theorem total_cont : Continuous (fun t : GroupQ × (Edge N M T → ℍ) => total D t.1 t.2) :=
  continuous_finsetSum _ fun x _ => bill_cont s p x

end KSVacuum.Haar.Forest.Rect.TreeChart.Twisted
