import KSVacuum.WeakGaussianGram
import KSVacuum.WeakGaussianModes
import KSVacuum.TreeParent

/-!
# Euclidean coordinates in spatial tree order
-/

noncomputable section
open Finset Real MeasureTheory Filter Topology
open scoped Classical
namespace KSVacuum.Weak.Gaussian.Spatial

open Matrix
open scoped Quaternion

open Hodge Oscillator Initialization QuotientVolume
variable {N M : ℕ} (hn : 0 < N) (r : Plan N M)

def arrivals : Coordinates.Time hn ≃ Haar.Branch N where
  toFun i := ⟨parentEdge i.val,(parent_tree hn i.val i.property).1⟩
  invFun e := ⟨Haar.target hn e.val,by
    have h := (branch_parent hn e.val e.property).2
    intro t
    have k : Haar.target hn e.val = root hn := t
    have q := (depth_root hn _).mpr k
    omega⟩
  left_inv i := Subtype.ext (target_parent hn i.val i.property)
  right_inv e := Subtype.ext (branch_parent hn e.val e.property).1

abbrev Slot (hn : 0 < N) := GaugeSlot hn ⊕ Index N

def ordered : Slot hn ≃ (Haar.Edge N × Fin 3) :=
  ((Equiv.sumCongr ((arrivals hn).prodCongr (Equiv.refl _)) (labels hn)).trans
    (Equiv.sumProdDistrib _ _ _).symm).trans
      ((Equiv.sumCompl Haar.onTree).prodCongr (Equiv.refl _))

def componentAt (A : Links) (z : Haar.Edge N × Fin 3) :=
  part (A (liftSite z.1.1) z.1.2) z.2

def rows : Links →ₗ[ℝ] (Slot hn → ℝ) where
  toFun A z := componentAt A (ordered hn z)
  map_add' A B := by
    funext z
    simp only [Pi.add_apply]
    generalize e : ordered hn z = w
    rcases w with ⟨j,i⟩
    fin_cases i <;> rfl
  map_smul' c A := by
    funext z
    simp only [Pi.smul_apply,RingHom.id_apply]
    generalize e : ordered hn z = w
    rcases w with ⟨j,i⟩
    fin_cases i <;> rfl

theorem rows_tree (A : Links) (v : Coordinates.Time hn) (a : Fin 3) :
    rows hn A (.inl (v,a)) =
      part (A (liftSite (parentEdge v.val).1) (parentEdge v.val).2) a := rfl

theorem rows_free (A : Links) (i : Index N) :
    rows hn A (.inr i) = pack N A (labels hn i) := rfl

theorem rows_total {A : Links} (h : Angular A) :
    rows hn A ⬝ᵥ rows hn A = totalMass N A := by
  have q (e : Haar.Edge N) :
      ∑ i : Fin 3, componentAt A (e,i) * componentAt A (e,i) =
        ‖A (liftSite e.1) e.2‖^2 := by
    rw [sq,← Quaternion.normSq_eq_norm_mul_self,Quaternion.normSq_def']
    simp [componentAt,part,Fin.sum_univ_three,h _ _,add_assoc,sq]
  have b := Equiv.sum_comp (ordered hn) (fun w => componentAt A w * componentAt A w)
  refine b.trans ?_
  rw [Fintype.sum_prod_type]
  simp_rw [q]
  rw [Fintype.sum_prod_type]
  change ∑ v : Sites N, ∑ a ∈ ({Axis.x,Axis.y} : Finset Axis), ‖A (liftSite v) a‖^2 = _
  simp only [sum_insert (show Axis.x ∉ ({Axis.y} : Finset Axis) by simp),sum_singleton,
    sum_add_distrib]
  rfl

end KSVacuum.Weak.Gaussian.Spatial
