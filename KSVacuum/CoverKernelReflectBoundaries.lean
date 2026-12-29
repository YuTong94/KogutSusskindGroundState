import KSVacuum.CoverKernelReflectPattern

/-!
# Retained cuts of a disjoint family of cyclic intervals
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Classical ENNReal Quaternion InnerProductSpace
namespace KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
open Physical.PW.Micro
open Function (uncurry)

namespace Sparse

variable {I : Type} {T w : ℕ} (x : I → ZMod T)

def boundary (w : ℕ) : Set (ZMod T) :=
  {y | ∀ i j, j < w → y ≠ x i + ↑(j+1:ℕ)}

def size (w : ℕ) (y : ZMod T) : ℕ := if y ∈ Set.range x then w else 0

def pattern (r : I → Bool) (y : ZMod T) : Option Bool :=
  if h : y ∈ Set.range x then some (r h.choose) else none

theorem pattern_width (r : I → Bool) (y : ZMod T) : width w (pattern x r y) = size x w y := by
  unfold pattern size
  split <;> rfl

variable {x} (p : Function.Injective (fun u : I × Fin (w+1) => x u.1 + ↑u.2.val))
include p

theorem separate {i k : I} {j l : ℕ} (a : j ≤ w) (b : l ≤ w)
    (e : x i + ↑j = x k + ↑l) : i = k ∧ j = l := by
  have h : ((i,⟨j,Nat.lt_succ_of_le a⟩) : I × Fin (w+1)) = (k,⟨l,Nat.lt_succ_of_le b⟩) := p e
  exact ⟨congrArg Prod.fst h,congrArg (fun z => z.2.val) h⟩

theorem origins : Function.Injective x := by
  intro i k e
  exact (separate p (i := i) (k := k) (Nat.zero_le w) (Nat.zero_le w) (by rw [e])).1

theorem start (i : I) : x i ∈ boundary x w := by
  intro k j b e
  have s := (separate p (i := i) (k := k) (Nat.zero_le w) (show j+1 ≤ w from b) (by simpa using e)).2
  omega

theorem next_boundary {y : ZMod T} (b : y ∈ boundary x w) :
    y + ↑(size x w y+1) ∈ boundary x w := by
  intro i j a e
  simp only [Nat.cast_succ,← add_assoc] at e
  have f := add_right_cancel e
  by_cases l : y ∈ Set.range x
  · rw [size,ite_eq_left l] at f
    obtain ⟨k,rfl⟩ := l
    have h := (separate p le_rfl a.le f).2
    omega
  rw [size,ite_eq_right l,Nat.cast_zero,add_zero] at f
  cases j with
  | zero =>
    rw [Nat.cast_zero,add_zero] at f
    exact l ⟨i,f.symm⟩
  | succ j => exact b i j (by omega) f

theorem any_boundary : (boundary x w).Nonempty := by
  by_cases h : Nonempty I
  · exact ⟨_,start p h.some⟩
  exact ⟨0,fun i => (h ⟨i⟩).elim⟩

end Sparse

end KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
