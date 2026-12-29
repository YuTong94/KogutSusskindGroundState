import KSVacuum.CoverKernelReflectUniform

/-!
# Selecting a closed eight-cell tile and a containing double block
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Classical ENNReal Quaternion InnerProductSpace
namespace KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
open Physical.PW.Micro
open Function (uncurry)

namespace Tile

def tileOffset (b : Bool) : ℕ := if b then 4 else 0

variable {N J d : ℕ} [NeZero N] [NeZero J]

theorem tile_interior (e : N = J*8) (x : ZMod N) :
    ∃ (b : Bool) (i : ZMod J) (k : ℕ), 2 ≤ k ∧ k ≤ 5 ∧
      x = (Cut.uniform (w := 7) (↑(tileOffset b)) e).point i + ↑k := by
  obtain ⟨⟨i,j⟩,g⟩ := (Cut.uniform (w := 7) 0 e).cover.surjective (x-2)
  change (Cut.uniform (w := 7) 0 e).point i + ↑j.val = x-2 at g
  rw [Cut.uniform_point,zero_add,eq_sub_iff_add_eq] at g
  have a : j.val < 8 := j.isLt
  have b : ∃ (u : Bool) (k : ℕ), 2 ≤ k ∧ k ≤ 5 ∧ tileOffset u + k = j.val + 2 := by
    by_cases s : j.val < 4
    · exact ⟨false,j.val+2,by omega,by omega,by simp [tileOffset]⟩
    exact ⟨true,j.val-2,by omega,by omega,by change 4 + (j.val-2) = j.val + 2; omega⟩
  obtain ⟨u,k,l,h,q⟩ := b
  refine ⟨u,i,k,l,h,?_⟩
  rw [Cut.uniform_point,add_comm (↑(tileOffset u) : ZMod N),add_assoc,← Nat.cast_add,q,
    Nat.cast_add,Nat.cast_ofNat,← add_assoc]
  exact g.symm

theorem block_contains (e : N = J*(2*d)) (o y : ZMod N) :
    ∃ (b : Bool) (i : ZMod J) (r : ℕ), r < d ∧
      y = o + ↑(if b then d else 0) + ↑(i.val*(2*d)) + ↑r := by
  have h : d ≠ 0 := by
    intro k
    exact NeZero.ne N (by rw [e,k,mul_zero,mul_zero])
  have z : 2*d-1+1 = 2*d := by omega
  have q : N = J*(2*d-1+1) := by rw [z,e]
  obtain ⟨⟨i,j⟩,g⟩ := (Cut.uniform (w := 2*d-1) o q).cover.surjective y
  change (Cut.uniform (w := 2*d-1) o q).point i + ↑j.val = y at g
  rw [Cut.uniform_point,show i.val*(2*d-1+1) = i.val*(2*d) by rw [z]] at g
  have l : j.val < 2*d := j.isLt.trans_eq z
  by_cases s : j.val < d
  · refine ⟨false,i,j.val,s,?_⟩
    simpa using g.symm
  refine ⟨true,i,j.val-d,by omega,?_⟩
  rw [ite_eq_left rfl,add_right_comm o,add_assoc,← Nat.cast_add,Nat.add_sub_of_le (not_lt.mp s)]
  exact g.symm

end Tile

end KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
