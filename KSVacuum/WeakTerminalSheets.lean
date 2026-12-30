import KSVacuum.WeakMaxwellLower
import Mathlib.Topology.Algebra.Group.ZPow

/-!
# Continuity in both the holonomy and the terminal angles
-/

noncomputable section
open Finset Real MeasureTheory Filter Topology
open scoped Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.TreeChart.Twisted

open Weak Weak.TerminalChart Oscillator.Colour
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow
variable {L n : ℕ} [NeZero n] (hl : 0 < L)
variable {k : ℕ} {g f : Uneven.AxisMap k} {c γ J K : ℝ} {D : Responses g f c}

private theorem letter_factor (Ω : GroupQ) (z : Coordinates.Space hl (Fin n)) (i : Index) :
    letter hl Ω z i = turn (sheet n Ω i.1) (letter hl 1 z i) := by
  simp only [letter,sheet,one_zpow,turn_one]

theorem letter_joint (i : Index) :
    Continuous (fun t : GroupQ × Coordinates.Space hl (Fin n) => letter hl t.1 t.2 i) := by
  have u : Continuous (fun t : GroupQ × Coordinates.Space hl (Fin n) =>
      reprQ (sheet n t.1 i.1)) :=
    (show Continuous reprQ from continuous_subtypeVal).comp
      ((continuous_zpow (i.1 / (n:ℤ))).comp continuous_fst)
  have v : Continuous (fun t : GroupQ × Coordinates.Space hl (Fin n) => letter hl 1 t.2 i) :=
    ((letterLinear hl 1 i (n := n)).continuous_of_finiteDimensional).comp continuous_snd
  exact ((u.mul v).mul u.star).congr fun t => (letter_factor hl t.1 t.2 i).symm

theorem data_joint (a : Fin 3) (i : Index) :
    Continuous (fun t : GroupQ × Coordinates.Space hl (Fin n) => data hl t.1 t.2 a i) :=
  Complex.continuous_ofReal.comp ((coord a).continuous.comp (letter_joint hl i))

private theorem value_cont {X : Type} [TopologicalSpace X] (s : Assignment D γ J K)
    (p : 0 < γ) (v : Energy.Lattice) (b : X → Index → ℂ) (f : X → ℝ)
    (h : ∀ i, Continuous (fun t => b t i)) (q : Continuous f) (b₀ : ∀ x, 0 ≤ f x)
    (a : ∀ t i, ‖b t i‖ ≤ f t) : Continuous (fun t => D.value v (b t)) := by
  refine continuous_iff_continuousAt.2 fun y => ?_
  have m : ∀ᶠ t in 𝓝 y, ∀ i, ‖b t i‖ ≤
      (f y+1)*exp (γ/2*rootDist v i) := by
    have u : ∀ᶠ t in 𝓝 y, f t < f y+1 :=
      (q.tendsto y).eventually (gt_mem_nhds (by linarith))
    filter_upwards [u] with t ht i
    exact ((a t i).trans ht.le).trans
      (le_mul_of_one_le_right (by linarith [b₀ y])
        (Real.one_le_exp (mul_nonneg (half_pos p).le (root_nonneg _ _))))
  exact ((s.weight v).pair_tendsto (b := b)
    p (A := f y+1) (by linarith [b₀ y]) (fun i => (h i).tendsto y) m).re

theorem cell_joint (s : Assignment D γ J K) (p : 0 < γ) (v : Energy.Lattice) :
    Continuous (fun t : GroupQ × Coordinates.Space hl (Fin n) => cell hl D t.1 t.2 v) := by
  refine continuous_finsetSum _ fun a _ => ?_
  exact value_cont s p v (fun t : GroupQ × Coordinates.Space hl (Fin n) => data hl t.1 t.2 a)
    (fun t => ‖t.2‖) (data_joint hl a) continuous_snd.norm (fun _ => norm_nonneg _)
    (fun t => data_bound hl t.1 t.2 a)

theorem F_joint [NeZero L] (s : Assignment D γ J K) (p : 0 < γ) (b : ℝ) :
    Continuous (fun t : GroupQ × Coordinates.Space hl (Fin n) => F hl D b t.1 t.2) :=
  (continuous_finsetSum _ fun x _ => cell_joint hl s p (root x)).div_const _

end KSVacuum.Haar.Forest.Rect.TreeChart.Twisted
