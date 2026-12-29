import KSVacuum.VarianceSymmetryTiling

/-!
# Each marked angle has only one image in an unwrapped parent box
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas TreeChart TreeChart.Series Hessian.Coordinates
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow
variable {n m l N M T L J R : ℕ} (v : Energy.Lattice)

variable [NeZero N] [NeZero M] [NeZero T]

theorem source_lift (i : Edge N M T) (u : Near R (project N M T v) i.1) :
    ∃ e ∈ slotWindow v R, linkAt N M T e = i := by
  let z := relative (project N M T v) i.1
  have a : InBox z R := relative_short _ _ u
  have h₀ := a 0
  have h₁ := a 1
  have h₂ := a 2
  refine ⟨slotAt v z i.2,?_,?_⟩
  · simp only [slotAt,slotWindow,mem_product,mem_univ,mem_Icc,true_and]
    exact ⟨by omega,by omega,by omega⟩
  rw [linkAt_slotAt]
  exact Prod.ext (arrives ..) rfl

namespace ParentTiling
variable (h : ParentTiling n m l N M T) (fit : FitsWindow n m l R)
  (e : Index) (a : Series.distance v e ≤ R)
include fit a

theorem edge_unique (i : Edge N M T) (u : Near R (project N M T v) i.1)
    (b : linkAt n m l e = h.edge i) : linkAt N M T e = i := by
  obtain ⟨f,hf,r⟩ := source_lift v i u
  have t : linkAt n m l e = linkAt n m l f := by rw [← h.edge_linkAt f,r,b]
  have z := linkAt_injective (n := n) (m := m) (l := l) v R
    (by unfold FitsWindow at fit; omega) (by unfold FitsWindow at fit; omega)
    (by unfold FitsWindow at fit; omega) (slot_of_distance v R e a) hf t
  rwa [z]

variable (X : Color)

theorem local_insert :
    h.localAngles v R (insertColour (some (linkAt n m l e)) X) =
      insertColour (some (linkAt N M T e)) X := by
  funext i
  rw [localAngles_apply]
  by_cases q : linkAt N M T e = i
  · subst i
    have u := (linkAt_window (n := N) (m := M) (l := T) v e a).1
    rw [ite_eq_left u,h.edge_linkAt]
    simp [insertColour]
  by_cases u : Near R (project N M T v) i.1
  · have f : linkAt n m l e ≠ h.edge i := fun b => q (h.edge_unique v fit e a i u b)
    simp [u,insertColour,f,q]
  simp [u,insertColour,q]

theorem local_pick (small : R ≤ L) (large : R ≤ J) :
    h.localAngles v R (insertColour (treePick n m l L v e) X) =
      insertColour (treePick N M T J v e) X := by
  by_cases t : TreeEdge (displace v (Energy.Flow.origin e)) e.2.1
  · simp [treePick,t,insert_none]
  simp only [treePick,ite_eq_left (And.intro (a.trans small) t),
    ite_eq_left (And.intro (a.trans large) t)]
  exact h.local_insert v fit e a X

end ParentTiling

end KSVacuum.Haar.Forest.Rect.Mesh
