import KSVacuum.PWScatter

/-!
# Local isometries on the whole tree and free-link register
-/

noncomputable section
open Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical.PW
open Haar

set_option maxRecDepth 8000

open Tensor
variable {N n m k : ℕ}
open scoped Classical
namespace Step
variable (g : Step N)

def column (i : Labels N m n) : Register (Labels N (m+n) n) :=
  ∑ z, gate g.side z (g.read i) • EuclideanSpace.basisFun _ ℂ (g.scatter i z)

theorem column_ortho (m n : ℕ) : Orthonormal ℂ (g.column (m := m) (n := n)) := by
  apply orthonormal_iff_ite.mpr
  intro i j
  by_cases h : g.Same i j
  · rw [column,column,g.same_scatter h]
    have o := (EuclideanSpace.basisFun _ ℂ).orthonormal.comp _ (g.injective j)
    have e := Initialization.synthesis_inner o (fun z => gate g.side z (g.read i))
      (fun z => gate g.side z (g.read j))
    have k := gate_inner g.side (g.read i) (g.read j)
    rw [PiLp.inner_apply] at k
    have eq : g.read i = g.read j ↔ i = j := ⟨g.same_read h,congrArg _⟩
    simp only [eq] at k
    refine e.trans ?_
    by_cases a : i = j <;> simp only [a,↓reduceIte] at k ⊢ <;> exact k
  · have e : i ≠ j := by rintro rfl; exact h ⟨fun _ _ => rfl,fun _ _ => rfl⟩
    rw [ite_eq_right e,column,column,sum_inner]
    refine sum_eq_zero fun a _ => ?_
    rw [inner_sum]
    refine sum_eq_zero fun b _ => ?_
    rw [inner_smul_left,inner_smul_right,OrthonormalBasis.inner_eq_ite,
      ite_eq_right (fun w => h (g.same_of_eq w)),mul_zero,mul_zero]

def lift (m n : ℕ) : Register (Labels N m n) →ₗᵢ[ℂ] Register (Labels N (m+n) n) :=
  isometry _ (g.column_ortho m n)

theorem lift_apply (i : Labels N m n) :
    g.lift m n (EuclideanSpace.basisFun _ ℂ i) =
      ∑ z, gate g.side z (g.read i) • EuclideanSpace.basisFun _ ℂ (g.scatter i z) :=
  image _ _ _

end Step

end KSVacuum.Physical.PW
