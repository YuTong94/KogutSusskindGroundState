import KSVacuum.RegularActionWalk

/-!
# Local curvature estimates at both roots of a change of frame
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace ENNReal
namespace KSVacuum.Haar.Forest.Rect.TreeChart.RegularAction

open Atlas Finset Real
open Uneven.Slab.Elliptic.Exhaustion hiding origin project
open Energy.Flow
variable {N M T : ℕ} (U : Edge N M T → GroupQ)
  (v y b : Energy.Lattice) (e : Index) (i a : Fin 3)
variable {r R : ℕ} {δ C : ℝ}

theorem neighbors {u : ℤ × ℤ} (q : u ∈ hood v) : InBox (displace v (v.1,u)) 7 := by
  simp only [hood,mem_product,mem_Icc] at q
  intro i
  fin_cases i <;> simp [displace] <;> omega

theorem project_near (p : InBox (displace v y) r) :
    Near r (project N M T v) (project N M T y) := by
  exact ⟨⟨y.2.1-v.2.1,p 0,by simp [project]⟩,⟨y.2.2-v.2.2,p 1,by simp [project]⟩,
    ⟨y.1-v.1,p 2,by simp [project]⟩⟩

theorem extend_box (p : InBox (displace v y) R) (q : InBox (displace y b) r) :
    InBox (displace v b) (R+r) := by
  intro i
  have s := p i
  have t := q i
  fin_cases i <;> simp [displace] at s t ⊢ <;> omega

theorem tip_mem (p : InBox (displace y (origin e)) r) :
    InBox (displace y (Energy.Flow.tip e)) (r+1) := by
  intro i
  have t := p i
  have d := p e.2.1
  rw [← at_tip,advanceAt,Function.update_apply]
  split <;> omega

variable (p : InBox (displace v y) 7) (u : 0 ≤ δ)
  (h : Folding.LocalBound U (project N M T v) (7+r) δ)

include p u h

theorem link_small (q : InBox (displace y (origin e)) r) :
    dist (faceLink U v e) 1 ≤ 2*((7+r:ℕ):ℝ)*δ :=
  small_loop _ _ _ _ (extend_box _ _ _ p q) h u

theorem link_rotated (q : InBox (displace y (origin e)) r) :
    dist (faceLink (rotated U v y) y e) 1 ≤ 2*((7+r:ℕ):ℝ)*δ := by
  rw [rotated_dist]
  have b : Folding.LocalBound U (project N M T y) r δ :=
    fun z w => h z ((project_near _ _ p).trans w)
  refine (small_loop _ _ _ _ q b u).trans ?_
  gcongr
  exact Nat.le_add_left _ _

theorem change_small (q : InBox (displace y b) r) :
    dist (transport U v y b) 1 ≤ 3*r*(2*((7+r:ℕ):ℝ)*δ) := by
  have d := tree_distance y b (transport U v y) q
    (show 0 ≤ 2*((7+r:ℕ):ℝ)*δ by positivity)
    (fun j t hj => (transport_tree U v y j t).trans_le (link_small U v y j p u h hj))
  rwa [transport_self] at d

end KSVacuum.Haar.Forest.Rect.TreeChart.RegularAction
