import KSVacuum.RootedJetInterval
import KSVacuum.RootedJetMatrix
import KSVacuum.RectTreeAction
import KSVacuum.RectForestMesh

/-!
# Canonical cover cells and their bijection with the actual finite child sets
-/

noncomputable section
open Filter Topology Finset
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh

open TreeChart TreeChart.Series
open Uneven.Slab.Elliptic.Exhaustion hiding origin project
variable {k n m l N M T : ℕ} (P : Mesh k N M T n m l) (v : Energy.Lattice)

def coverOwner (x : Energy.Lattice) :=
  (P.time.axis.cell x.1,P.east.axis.cell x.2.1,P.north.axis.cell x.2.2)

def coverChildren : Finset Energy.Lattice :=
  (P.time.childrenAt v.1) ×ˢ ((P.east.childrenAt v.2.1) ×ˢ (P.north.childrenAt v.2.2))

theorem coverChildren_mem (x : Energy.Lattice) : x ∈ P.coverChildren v ↔ P.coverOwner x = v := by
  rcases v with ⟨a,b,c⟩
  simp only [coverChildren,mem_product,Partition.mem_childrenAt,coverOwner,Prod.mk.injEq]

theorem coverChildren_card : (P.coverChildren v).card ≤ (k+1)^3 := by
  rw [coverChildren,card_product,card_product,pow_succ,pow_two,mul_assoc]
  exact Nat.mul_le_mul (P.time.childrenAt_card _) (Nat.mul_le_mul
    (P.east.childrenAt_card _) (P.north.childrenAt_card _))

variable [NeZero N] [NeZero M] [NeZero T]

theorem coverOwner_projects (x : Energy.Lattice) :
    P.parentCell (project N M T x) = project n m l (P.coverOwner x) := by
  simp only [project,coverOwner,parentCell,Partition.owner_cast]

theorem child_injective (x : Energy.Lattice) (hx : x ∈ P.coverChildren v)
    (y : Energy.Lattice) (hy : y ∈ P.coverChildren v)
    (h : project N M T x = project N M T y) : x = y := by
  simp only [coverChildren,mem_product] at hx hy
  simp only [project,Prod.mk.injEq] at h
  exact Prod.ext (P.time.childrenAt_injective _ hx.1 hy.1 h.2.2)
    (Prod.ext (P.east.childrenAt_injective _ hx.2.1 hy.2.1 h.1)
      (P.north.childrenAt_injective _ hx.2.2 hy.2.2 h.2.1))

variable [NeZero n] [NeZero m] [NeZero l]

theorem child_surjective (x : Vert N M T) (h : P.parentCell x = project n m l v) :
    ∃ y ∈ P.coverChildren v, project N M T y = x := by
  simp only [parentCell,project,Prod.mk.injEq] at h
  obtain ⟨i,hi,ei⟩ := P.east.childrenAt_surjective _ _ h.1
  obtain ⟨j,hj,ej⟩ := P.north.childrenAt_surjective _ _ h.2.1
  obtain ⟨u,hu,eu⟩ := P.time.childrenAt_surjective _ _ h.2.2
  exact ⟨(u,i,j),mem_product.mpr ⟨hu,mem_product.mpr ⟨hi,hj⟩⟩,Prod.ext ei (Prod.ext ej eu)⟩

end KSVacuum.Haar.Forest.Rect.Mesh
