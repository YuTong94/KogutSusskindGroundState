import KSVacuum.RootedJetFrame

/-!
# Reconstruction from all tree slots in a box and the exact gauge remainder
-/

noncomputable section
open Filter Topology MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace ENNReal
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas TreeChart TreeChart.Series Linearized Real Finset
open Uneven.Slab.Elliptic.Exhaustion hiding origin project
open Energy.Flow hiding tip
variable {n m l R d : ℕ} [NeZero n] [NeZero m] [NeZero l]
  (v : Energy.Lattice) (A : Edge n m l → ℍ) (x : Vert n m l) (e : Edge n m l)
  (i j : Fin 3) (a : Index) (s : Linearized.Skew A) (fit : FitsWindow n m l R)

def markedBox (v : Energy.Lattice) (R : ℕ) : Finset Series.Slot :=
  slotWindow v R ×ˢ univ

def reconstructed (v : Energy.Lattice) (R : ℕ) (A : Edge n m l → ℍ) :=
  slotProbe n m l R v (markedBox v R) (fun q => readSlot n m l v q A)

omit [NeZero n] [NeZero m] [NeZero l] in
theorem reconstructed_zero (h : ∀ a, treePick n m l R v a ≠ some e) :
    reconstructed v R A e = 0 := by
  simp only [reconstructed,slotProbe,Finset.sum_apply,Pi.smul_apply]
  exact sum_eq_zero fun q _ => by simp [boxDirection,insertColour,h]

omit [NeZero n] [NeZero m] [NeZero l] in
theorem picked_link (h : treePick n m l R v a = some e) :
    Series.distance v a ≤ R ∧ ¬ TreeEdge (displace v (Energy.Flow.origin a)) a.2.1 ∧
      linkAt n m l a = e := by
  unfold treePick at h
  split at h
  · rename_i u
    exact ⟨u.1,u.2,Option.some.inj h⟩
  contradiction

omit [NeZero n] [NeZero m] [NeZero l] in
theorem reconstructed_outside (b : ¬ inWindow (project n m l v) R e) :
    reconstructed v R A e = 0 := by
  apply reconstructed_zero
  intro a h
  obtain ⟨u,_,rfl⟩ := picked_link v e a h
  exact b (linkAt_window v a u)

include s fit

omit [NeZero n] [NeZero m] [NeZero l] in
theorem reconstructed_link (b : Series.distance v a ≤ R) :
    reconstructed v R A (linkAt n m l a) j = readSlot n m l v (a,j) A := by
  by_cases z : TreeEdge (displace v (Energy.Flow.origin a)) a.2.1
  · rw [tree_read_zero v A j a s z]
    suffices reconstructed v R A (linkAt n m l a) = 0 by rw [this]; rfl
    apply reconstructed_zero
    intro i h
    obtain ⟨y,f,q⟩ := picked_link v _ i h
    have e := linkAt_injective v R (by unfold FitsWindow at fit; omega)
      (by unfold FitsWindow at fit; omega) (by unfold FitsWindow at fit; omega)
      (slot_of_distance v R i y) (slot_of_distance v R a b) q
    exact f (e ▸ z)
  have u : treePick n m l R v a = some (linkAt n m l a) :=
    ite_eq_left (And.intro b z)
  apply probe_value v fit _ _ _ j (a,j) (mem_product.mpr ⟨slot_of_distance v R a b,mem_univ _⟩)
  simp [boxDirection,insertColour,u,Hessian.Coordinates.axis_at]

theorem reconstructed_inside (b : inWindow (project n m l v) R e) :
    reconstructed v R A e = centredField (project n m l v) A e := by
  obtain ⟨h,t⟩ := window_lift v fit e b
  funext j
  exact (congrArg (fun a => reconstructed v R A a j) h.symm).trans
    ((reconstructed_link v A j _ s fit t).trans (centred_local v A e j fit b.1))

end KSVacuum.Haar.Forest.Rect.Mesh
