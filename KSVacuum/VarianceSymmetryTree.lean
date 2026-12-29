import KSVacuum.VarianceSymmetryIsotropy

/-!
# Taylor slots from nontree links inside a finite lifted coordinate box
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas TreeChart TreeChart.Series Hessian.Coordinates
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow
variable {n m l : ℕ}

/-- Both endpoints must be in the chosen lift. Tree links are held at the identity. -/
def treePick (n m l L : ℕ) (v : Energy.Lattice) (e : Index) : Option (Edge n m l) :=
  if Series.distance v e ≤ L ∧ ¬ TreeEdge (displace v (Energy.Flow.origin e)) e.2.1
    then some (project n m l (Energy.Flow.origin e),e.2.1) else none

def slotWindow (v : Energy.Lattice) (L : ℕ) : Finset Index :=
  Icc (v.1-L) (v.1+L) ×ˢ (univ ×ˢ
    (Icc (v.2.1-L) (v.2.1+L) ×ˢ Icc (v.2.2-L) (v.2.2+L)))

def slotLists (v : Energy.Lattice) (L d : ℕ) : Finset (Slots d) :=
  Fintype.piFinset fun _ => slotWindow v L ×ˢ univ

variable (v : Energy.Lattice) (L : ℕ) (e : Index)

theorem slot_of_distance (b : Series.distance v e ≤ L) : e ∈ slotWindow v L := by
  have a := (in_radius v e).1
  have x := (a 0).trans b
  have y := (a 1).trans b
  have z := (a 2).trans b
  simp only [slotWindow,mem_product,mem_univ,mem_Icc,true_and]
  simp [displace,Energy.Flow.origin] at x y z
  exact ⟨by omega,by omega,by omega⟩

variable [NeZero n] [NeZero m] [NeZero l]
  (F : Energy.Lattice → (Edge n m l → Color) → ℝ) (d : ℕ) (q : Slots d)

theorem tree_slot_zero (i : Fin d)
    (h : TreeEdge (displace v (Energy.Flow.origin (q i).1)) (q i).1.2.1) :
    jetTensor (treePick n m l L) F d v q = 0 :=
  jetTensor_missing _ _ _ _ _ i (by simp [treePick,h])

theorem outside_slot_zero (i : Fin d) (h : L < Series.distance v (q i).1) :
    jetTensor (treePick n m l L) F d v q = 0 :=
  jetTensor_missing _ _ _ _ _ i (by simp [treePick,h.not_ge])

theorem tensor_slots (a : jetTensor (treePick n m l L) F d v q ≠ 0) :
    q ∈ slotLists v L d ∧ reach v q ≤ L := by
  have h (i : Fin d) : Series.distance v (q i).1 ≤ L := by
    by_contra! r
    exact a (outside_slot_zero v L F d q i r)
  constructor
  · exact Fintype.mem_piFinset.mpr fun i => mem_product.mpr
      ⟨slot_of_distance v L (q i).1 (h i),mem_univ _⟩
  exact Finset.sup_le fun i _ => h i

theorem treeJet_summable (α : ℝ) :
    Summable (fun q => weight α v q * |jetTensor (treePick n m l L) F d v q|) := by
  apply summable_of_ne_finset_zero (s := slotLists v L d)
  intro q h
  have a : jetTensor (treePick n m l L) F d v q = 0 :=
    Classical.byContradiction fun u => h (tensor_slots v L F d q u).1
  rw [a,abs_zero,mul_zero]

end KSVacuum.Haar.Forest.Rect.Mesh
