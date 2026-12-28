import KSVacuum.RotationImages

/-!
# Changing color frames at every spacetime location
-/

noncomputable section
open Finset Matrix
namespace KSVacuum.CircleLog
open Uneven.Slab _root_.Unitary
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable {T : ℕ} {α M a b r : ℝ}

variable {O : Rotation J} {U : unitary (Square J)} {θ : J → ℝ} {z : ℤ → ℝ}

theorem BasisOf.series (h : BasisOf O U θ) (ht : 0 < T) (ha : 0 ≤ α)
    (l : Summable (cost α fun m => (z m:ℂ))) (d : ℤ) (i j : J) :
    (∑ k, (colors T O z d i k:ℂ) * U.val k j) =
      U.val i j * images T (θ j/T) (fun m => (z m:ℂ)) d := by
  simp only [colors,Matrix.of_apply,Complex.ofReal_tsum,← tsum_mul_right]
  have p (k : J) (_ : k ∈ univ) :
      Summable (fun m => (portion T O z d i k m:ℂ) * U.val k j) :=
    (summable_portion O ha l d i k).mul_right _
  rw [← Summable.tsum_finsetSum p,images,← tsum_mul_left]
  exact tsum_congr fun m => h.row ht d m i j

def frame (I : Type) [DecidableEq I] (U : Square J) : Square (I × J) :=
  Matrix.of fun i j => if i.1 = j.1 then U i.2 j.2 else 0

omit [DecidableEq J] in
theorem right_frame (V : Square J) (A : Square (I × J)) (i j : I × J) :
    (A * frame I V) i j = ∑ k, A i (j.1,k) * V k j.2 := by
  rw [Matrix.mul_apply,Fintype.sum_prod_type,sum_eq_single j.1]
  · simp [frame]
  · intro x _ h
    simp [frame,h]
  simp

omit [DecidableEq J] in
theorem left_frame (V : Square J) (A : Square (I × J)) (i j : I × J) :
    (frame I V * A) i j = ∑ k, V i.2 k * A (i.1,k) j := by
  rw [Matrix.mul_apply,Fintype.sum_prod_type,sum_eq_single i.1]
  · simp [frame]
  · intro x _ h
    simp [frame,Ne.symm h]
  simp

omit [DecidableEq J] in
theorem frame_mul (V W : Square J) : frame I V * frame I W = frame I (V*W) := by
  ext i j
  rw [right_frame]
  by_cases h : i.1 = j.1 <;> simp [frame,h,Matrix.mul_apply]

omit [Fintype I] [Fintype J] in
theorem frame_one : frame I (1 : Square J) = 1 := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp [frame,Matrix.one_apply,ite_and]

omit [Fintype I] [Fintype J] [DecidableEq J] in
theorem frame_adjoint (V : Square J) : (frame I V)ᴴ = frame I Vᴴ := by
  ext i j
  by_cases e : i.1 = j.1
  · simp [frame,e]
  simp [frame,e,Ne.symm e]

theorem frame_unitary (I : Type) [Fintype I] [DecidableEq I] (U : unitary (Square J)) :
    frame I U.val ∈ unitary (Square (I × J)) := by
  apply Matrix.mem_unitaryGroup_iff.mpr
  rw [star_eq_conjTranspose,frame_adjoint,frame_mul,← star_eq_conjTranspose,U.property.2,frame_one]

end KSVacuum.CircleLog
