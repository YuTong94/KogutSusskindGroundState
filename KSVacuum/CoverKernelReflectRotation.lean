import KSVacuum.CoverKernelReflectPanel
import KSVacuum.MicroHeatReindex

/-!
# Cyclic rotation of lattice axes and the three transfer directions
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Classical ENNReal Quaternion InnerProductSpace
namespace KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
open Physical.PW.Micro
open Function (uncurry)

variable {N M T : ℕ}

def roll (N M T : ℕ) : Vert M T N ≃ Vert N M T where
  toFun v := (v.2.2,v.1,v.2.1)
  invFun v := (v.2.1,v.2.2,v.1)
  left_inv _ := rfl
  right_inv _ := rfl

def turnAxis : Equiv.Perm (Fin 3) where
  toFun := ![1,2,0]
  invFun := ![2,0,1]
  left_inv := by decide
  right_inv := by decide

def rollEdges (N M T : ℕ) : Edge M T N ≃ Edge N M T :=
  (roll N M T).prodCongr turnAxis

theorem roll_step (v : Vert M T N) (i : Fin 3) :
    roll N M T (v+step i) = roll N M T v + step (turnAxis i) := by
  fin_cases i <;> rfl

variable (A B C : Crossing) (U : Edge N M T → GroupQ)

theorem roll_face (v : Vert M T N) (i j : Fin 3) :
    faceWeight C (U ∘ rollEdges N M T) v i j =
      faceWeight C U (roll N M T v) (turnAxis i) (turnAxis j) := by
  simp only [faceWeight,Function.comp_apply,rollEdges,Equiv.prodCongr_apply,Prod.map_apply,roll_step]

variable [NeZero N] [NeZero M] [NeZero T]

theorem roll_product :
    latticeProduct B C A (relabel (rollEdges N M T) U) = latticeProduct A B C U := by
  rw [latticeProduct,latticeProduct,← (roll N M T).prod_comp]
  refine prod_congr rfl fun v _ => ?_
  change faceWeight B (U ∘ rollEdges N M T) v 1 2 *
    faceWeight C (U ∘ rollEdges N M T) v 2 0 * faceWeight A (U ∘ rollEdges N M T) v 0 1 = _
  rw [roll_face,roll_face,roll_face,mul_comm _ (faceWeight A _ _ _ _),← mul_assoc]
  rfl

def latticeMass (N M T : ℕ) [NeZero N] [NeZero M] [NeZero T] (A B C : Crossing) :=
  ∫ U, latticeProduct A B C U ∂product probability (Edge N M T)

theorem roll_mass :
    latticeMass N M T A B C = latticeMass M T N B C A := by
  unfold latticeMass
  rw [← (relabel_law (rollEdges N M T)).integral_comp'
    (fun V => latticeProduct B C A V)]
  exact integral_congr_ae (Eventually.of_forall fun V => (roll_product A B C V).symm)

end KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
