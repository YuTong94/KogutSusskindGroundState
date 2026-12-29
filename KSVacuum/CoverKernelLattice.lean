import KSVacuum.CoverKernelSpectrum
import KSVacuum.CoverKernelProject
import KSVacuum.CoverKernelVolume

/-!
# Spectrum, sums over translates, and row decay on the three-dimensional torus
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Hessian.Cover

namespace Sheets

variable {I : Type} {n m l r : ℕ}


variable {G : Grid (Lift I)} {A : Lift I → Lift I → ℝ} {α c C V : ℝ} {k : ℕ}

theorem contracts_line [NeZero n] (x y : ZMod n) (u v : ℤ) :
    (Grid.cycle n).dist x y ≤ line.dist (coordinate x u) (coordinate y v) := by
  apply ZMod.natAbs_min_of_le_div_two n (x-y).valMinAbs (coordinate x u - coordinate y v)
  · rw [ZMod.coe_valMinAbs,Int.cast_sub,reduction,reduction]
  exact ZMod.natAbs_valMinAbs_le _

theorem contracts [NeZero n] [NeZero m] [NeZero l] (p : I → Grid.Sites n m l) :
    (quotient I).Contracts (grid p) ((Grid.torus n m l).pull p) := by
  intro x y
  rw [Grid.d,Grid.d,Nat.cast_le]
  exact max_le_max
    (contracts_line (p x.1).1 (p y.1).1 x.2.1 y.2.1)
    (max_le_max (contracts_line (p x.1).2.1 (p y.1).2.1 x.2.2.1 y.2.2.1)
      (contracts_line (p x.1).2.2 (p y.1).2.2 x.2.2.2 y.2.2.2))

variable [DecidableEq I]

theorem matrix_lifts (h : Rows G α C A) (i j : I) :
    (quotient I).matrix A i j = ∑' z : Sheet, A (i,0) (j,z) := by
  rw [Period.matrix_apply,Period.row,
    ((quotient I).masked h ((quotient I).lift i) j).tsum_prod,tsum_eq_single j]
  · simp [quotient]
  intro k e
  simp [quotient,e]

theorem hermitian (h : Rows G α C A) (j : Invariant A) (s : ∀ x y, A x y = A y x) :
    ((quotient I).matrix A).IsHermitian := by
  apply Matrix.ext
  intro i k
  rw [Matrix.conjTranspose_apply,star_trivial,matrix_lifts h,matrix_lifts h,
    ← (Equiv.neg Sheet).tsum_eq (fun z => A (i,0) (k,z))]
  refine tsum_congr fun z => ?_
  change A (k,0) (i,z) = A (i,0) (k,-z)
  rw [s]
  simpa only [add_neg_cancel,zero_add] using (j i z k 0 (-z)).symm

variable [Fintype I]

theorem positive (h : Coercive G α c C V k A) (j : Invariant A)
    (s : ∀ x y, A x y = A y x) : ((quotient I).matrix A).PosDef :=
  h.posDef j.joint.compatible (hermitian h.row j s)

theorem product_images {B : Lift I → Lift I → ℝ} {D : ℝ} (a : Rows G α C A)
    (b : Rows G α D B) (j : Invariant B) (i : I) :
    ((quotient I).matrix A * (quotient I).matrix B) i i - comp A B (i,0) (i,0) =
      ∑' z : Sheet, if z = 0 then 0 else ∑' y, A (i,0) y * B y (i,z) := by
  rw [← (quotient I).product a b j.joint.compatible,matrix_lifts (a.product b)]
  have v : Summable (fun z : Sheet => comp A B (i,0) (i,z)) :=
    ((a.product b).summable (i,0)).comp_injective
      (show Function.Injective (fun z : Sheet => (i,z)) from fun _ _ e => (Prod.mk.inj e).2)
  rw [← (hasSum_ite_eq (0:Sheet) (comp A B (i,0) (i,0))).tsum_eq,
    ← v.tsum_sub (hasSum_ite_eq (0:Sheet) _).summable]
  exact tsum_congr fun z => by by_cases e : z = 0 <;> simp [e,comp]

end Sheets

end KSVacuum.Hessian.Cover
