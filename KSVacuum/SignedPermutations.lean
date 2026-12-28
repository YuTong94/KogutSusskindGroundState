import KSVacuum.TaylorSimulation

/-!
# Unitary signed permutations in an arbitrary orthonormal basis

The phase and transposition gates below will be used on a small
group of links, tensored with the identity on all spectators.
-/

noncomputable section
open Finset ContinuousLinearMap
open scoped InnerProductSpace Classical
namespace KSVacuum.LCU

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] {ι : Type} [Fintype ι]
  (b : OrthonormalBasis ι ℂ E) (e : Equiv.Perm ι) (s : ι → Bool)

def signed : E →L[ℂ] E :=
  (b.toBasis.constr ℂ (fun i => if s i then b (e i) else -b (e i))).toContinuousLinearMap

theorem signed_apply (i : ι) :
    signed b e s (b i) = if s i then b (e i) else -b (e i) := by
  simpa only [b.coe_toBasis] using! b.toBasis.constr_basis ℂ
    (fun j => if s j then b (e j) else -b (e j)) i

omit [FiniteDimensional ℂ E] in
theorem basis_ext {A B : E →L[ℂ] E} (h : ∀ i, A (b i) = B (b i)) : A = B := by
  ext1 v
  rw [← b.sum_repr v,map_sum,map_sum]
  exact sum_congr rfl fun i _ => by rw [map_smul,map_smul,h]

theorem signed_inner (i j : ι) :
    ⟪signed b e s (b i), signed b e s (b j)⟫_ℂ = ⟪b i,b j⟫_ℂ := by
  rw [signed_apply,signed_apply]
  by_cases h : i = j
  · subst j
    split <;> simp
  simp only [b.inner_eq_zero h]
  split <;> split <;> simp [b.inner_eq_zero (e.injective.ne h)]

theorem signed_unit [CompleteSpace E] : signed b e s ∈ unitary (E →L[ℂ] E) := by
  have left : star (signed b e s)*signed b e s = 1 := by
    apply basis_ext b
    intro i
    apply b.repr.injective
    ext j
    rw [b.repr_apply_apply,b.repr_apply_apply,product_apply,star_eq_adjoint,
      adjoint_inner_right,signed_inner]
    rfl
  have l : Function.LeftInverse (star (signed b e s) : E →L[ℂ] E) (signed b e s) :=
    fun v => DFunLike.congr_fun left v
  have surj : Function.Surjective (signed b e s) :=
    LinearMap.injective_iff_surjective (f := (signed b e s).toLinearMap) |>.mp l.injective
  refine ⟨left,?_⟩
  ext1 v
  obtain ⟨w,rfl⟩ := surj v
  exact congrArg (signed b e s) (l w)

end KSVacuum.LCU
