import KSVacuum.RootedJetPlaquette

/-!
# Linearity of circulation evaluations on lifted paths
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace
namespace KSVacuum.Haar.Forest.Rect.TreeChart

open Atlas Linearized Multiplicative
open Uneven.Slab.Elliptic.Exhaustion hiding origin project
open Energy.Flow
variable {N M T : ℕ} (x : Vert N M T) (z : Fin 3 → ℤ) (i : Fin 3)
  (A B : Edge N M T → ℍ) (t : ℝ) (v : Energy.Lattice) (q : Series.Slot)

theorem segment_affine (d : ℕ) :
    (segment (linear (A+t • B)) x i d).toAdd =
    (segment (linear A) x i d).toAdd + t • (segment (linear B) x i d).toAdd := by
  induction d generalizing x with
  | zero => simp [segment]
  | succ d ih =>
    simp only [segment,toAdd_mul,ih,smul_add]
    simp only [linear,toAdd_ofAdd,Pi.add_apply,Pi.smul_apply]
    abel

theorem walk_affine (d : ℤ) :
    (walk (linear (A+t • B)) x i d).toAdd =
    (walk (linear A) x i d).toAdd + t • (walk (linear B) x i d).toAdd := by
  cases d
  · exact segment_affine _ _ _ _ _ _
  simp only [walk,toAdd_inv,segment_affine,smul_neg]
  abel

theorem potential_affine :
    potential x z (A+t • B) = potential x z A + t • potential x z B := by
  simp only [potential,connector,toAdd_mul,walk_affine,smul_add]
  abel

theorem circulation_affine :
    circulation x z i (A+t • B) = circulation x z i A + t • circulation x z i B := by
  simp only [circulation,potential_affine,Pi.add_apply,Pi.smul_apply,smul_sub,smul_add]
  abel

theorem colour_smul (a : ℍ) : colour (t • a) i = t * colour a i := by
  fin_cases i <;> simp [colour] <;> ring

theorem reading_affine :
    (reading v (A+t • B) q.2 q.1).re =
      (reading v A q.2 q.1).re + t * (reading v B q.2 q.1).re := by
  simp only [reading,circulation_affine,colour_add,colour_smul,Complex.ofReal_re]

def readSlot (N M T : ℕ) (v : Energy.Lattice) (q : Series.Slot) :
    (Edge N M T → ℍ) →ₗ[ℝ] ℝ where
  toFun A := (reading v A q.2 q.1).re
  map_add' A B := by simpa only [one_smul,one_mul] using reading_affine A B 1 v q
  map_smul' t A := by
    have h := reading_affine 0 0 1 v q (N := N) (M := M) (T := T)
    simp only [one_smul,zero_add,one_mul] at h
    have z : (reading v (0 : Edge N M T → ℍ) q.2 q.1).re = 0 := by linarith only [h]
    simpa only [zero_add,z,RingHom.id_apply,smul_eq_mul] using reading_affine 0 A t v q

end KSVacuum.Haar.Forest.Rect.TreeChart
