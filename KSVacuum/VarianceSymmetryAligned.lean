import KSVacuum.VarianceSymmetryLift
import KSVacuum.VarianceSymmetryBox
import KSVacuum.RectVariationParents

/-!
# The Taylor angle vector agrees with the tree-aligned parent field in the entire interior
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas TreeChart TreeChart.Series
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow hiding tip
variable {n m l L : ℕ} (v : Energy.Lattice)

def windowLinks (W : Edge n m l → GroupQ) (x : Vert n m l) (L : ℕ) (e : Edge n m l) :=
  if inWindow x L e then changeFrame W (align W x) e else 1

variable (W : Edge n m l → GroupQ) (x : Vert n m l)

theorem windowLinks_agree {R : ℕ} (h : R < L) :
    Agree x R (changeFrame W (align W x)) (windowLinks W x L) := by
  intro i hi
  have a : inWindow x L i := ⟨hi.mono h.le,(hi.trans (near_tip i)).mono h⟩
  rw [windowLinks,ite_eq_left a]

variable [NeZero n] [NeZero m] [NeZero l] (p : FitsWindow n m l L)
include p

theorem windowLinks_angles :
    boxAngles n m l v L W = increment 1 (windowLinks W (project n m l v) L) := by
  funext i
  let x := project n m l v
  by_cases h : inWindow x L i
  · obtain ⟨u,t⟩ := window_lift v p i h
    have a := boxAngles_link (n := n) (m := m) (l := l) v L W
      (by have := p.1; omega) (by have := p.2.1; omega) (by have := p.2.2; omega)
      _ t
    rw [u,slotAt_origin] at a
    rw [a,increment,windowLinks,ite_eq_left h,Pi.one_apply,inv_one,mul_one]
    exact congrArg angle (aligned W x i.1 i.2 p h.1).symm
  have g (e : Index) : treePick n m l L v e ≠ some i := by
    intro r
    unfold treePick at r
    split at r
    · rename_i s
      have a : linkAt n m l e = i := Option.some.inj r
      exact h (a ▸ linkAt_window v e s.1)
    contradiction
  rw [boxAngles_zero v L W i g,increment,windowLinks,ite_eq_right h,
    Pi.one_apply,inv_one,mul_one,angle_one]

variable {δ : ℝ} (b : Curvature W δ)
include b

theorem windowLinks_small (i : Edge n m l) :
    dist (windowLinks W x L i) 1 ≤ 2*L*δ := by
  rw [windowLinks]
  split
  · rename_i h
    exact aligned_small W x b p i h.1
  rw [dist_self]
  have := b.nonneg
  positivity

theorem windowLinks_curvature :
    Curvature (windowLinks W x L) (4*(2*L*δ)) :=
  link_curvature _ (by have := b.nonneg; positivity) (windowLinks_small W x p b)

theorem boxAngles_norm :
    ‖boxAngles n m l v L W‖ ≤ Rect.logCost * (2*L*δ) := by
  rw [windowLinks_angles v W p]
  exact increment_norm (by have := b.nonneg; positivity) (windowLinks_small W _ p b)

theorem boxAngles_recovers (s : 2*L*δ < Chart.width/4) :
    shiftedParent 1 (boxAngles n m l v L W) = windowLinks W (project n m l v) L := by
  rw [windowLinks_angles v W p]
  exact parent_recovers (windowLinks_small W _ p b) s

end KSVacuum.Haar.Forest.Rect.Mesh
