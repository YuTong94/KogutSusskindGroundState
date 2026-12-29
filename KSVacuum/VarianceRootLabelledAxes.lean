import KSVacuum.VarianceRootLabelledGraph
import KSVacuum.RectInfluenceCut
import KSVacuum.RectVariationJoint

/-!
# Positions and multiplicities for the joint free and parent coordinate set
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas TreeChart TreeChart.Series Hessian Hessian.Coordinates Jets
open Perturbed.Variance Perturbed.Variance.Roots
variable {k n m l r N M T : ℕ}
variable (P : Mesh k N M T n m l) (x : Vert N M T) (v : Vert n m l)

theorem occupancy_injective {I A U : Type} [Fintype A] [Fintype U]
    (ρ : A → I) (f : A → U) (h : Function.Injective (fun i => (ρ i,f i))) :
    Occupancy ρ (Fintype.card U) := by
  intro i
  let S := univ.filter fun j => ρ j = i
  have t : Function.Injective (fun x : S => f x) := by
    intro y z e
    exact Subtype.ext (h (Prod.ext (((mem_filter.mp y.2).2).trans (mem_filter.mp z.2).2.symm) e))
  have u := Fintype.card_le_of_injective _ t
  rw [Fintype.card_coe] at u
  exact_mod_cast u

def parentSite (i : Label n m l) : Vert n m l := i.1.1

variable [NeZero n] [NeZero m] [NeZero l]

theorem parent_packed (n m l : ℕ) [NeZero n] [NeZero m] [NeZero l] :
    Packed (Hessian.Grid.torus n m l) parentSite 8 9 3 := by
  refine ⟨(Grid.torus_volume n m l).growth,by norm_num,?_,by norm_num⟩
  have h : Function.Injective (fun i : Label n m l => (parentSite i,i.1.2,i.2)) := by
    rintro ⟨⟨a,b⟩,c⟩ ⟨⟨x,y⟩,z⟩ e
    simp [parentSite] at e
    exact Prod.ext (Prod.ext e.1 e.2.1) e.2.2
  simpa using occupancy_injective parentSite (fun i : Label n m l => (i.1.2,i.2)) h

variable [NeZero N] [NeZero M] [NeZero T]

abbrev MixedAxis := P.Scalar ⊕ Label n m l

def mixSite : P.MixedAxis → Vert n m l := Sum.elim P.location parentSite

theorem free_packed :
    Packed (Hessian.Grid.torus n m l) P.location 8 (multiplicity k) 3 :=
  ⟨(Grid.torus_volume n m l).growth,by norm_num,
    by simpa only [Fintype.card_fin] using occupancy_injective P.location P.code P.location_injective,
    by positivity⟩

theorem mixed_packed :
    Packed (Hessian.Grid.torus n m l) P.mixSite 8 (multiplicity k+9) 3 :=
  P.free_packed.both (parent_packed n m l)

theorem child_packed :
    Packed (Hessian.Grid.torus n m l) P.parentCell 8 (((k:ℝ)+1)^3) 3 := by
  refine ⟨(Grid.torus_volume n m l).growth,by norm_num,?_,by positivity⟩
  have t := occupancy_injective P.parentCell (fun x => (P.identify x).2) P.identify_injective
  simpa only [Offset,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
    pow_succ,pow_zero,one_mul,mul_assoc] using t

end KSVacuum.Haar.Forest.Rect.Mesh
