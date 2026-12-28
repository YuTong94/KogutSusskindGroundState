import KSVacuum.CoordinateWave

/-!
# Electric eigenvalue on a coordinate and contraction of two derivatives
-/

noncomputable section
open Finset
open scoped Quaternion InnerProductSpace
namespace KSVacuum.Physical.Test
open Haar

variable {N : ℕ} (hn : 0 < N)

def generatorEquiv (N : ℕ) : Generator N ≃ Edge N × Fin 3 :=
  ⟨fun i => (edgeOf i,i.2.2),fun p => (p.1.2,p.1.1,p.2),fun _ => rfl,fun _ => rfl⟩

theorem sum_edge {E : Type*} [AddCommMonoid E] (v : Generator N → E) (e : Edge N)
    (h : ∀ i, edgeOf i ≠ e → v i = 0) :
    ∑ i, v i = ∑ k, v (e.2,e.1,k) := by
  rw [← Equiv.sum_comp (generatorEquiv N).symm,Fintype.sum_prod_type]
  apply sum_eq_single_of_mem e (mem_univ _)
  exact fun a _ ha => sum_eq_zero (fun k _ => h _ ha)

theorem laplace_coord (e : Edge N) (a : ℍ) :
    laplace hn (coord e a) = (3/4:ℂ) • coord e a := by
  unfold laplace
  rw [sum_edge _ e (by intro i hi; rw [D_sq_coord,ite_eq_right hi])]
  ext1 U
  rw [Fin.sum_univ_three]
  simp [D_sq_coord,edgeOf,Complex.real_smul]
  ring

theorem cross_coord (e l : Edge N) (a b : ℍ) :
    cross hn (coord e a) (coord l b) = if e = l then
      (1/4:ℂ) • ((⟪a,b⟫_ℝ:ℂ) • (1 : Functions N) - coord e a * coord l b) else 0 := by
  unfold cross
  rw [sum_edge _ e (by intro i hi; rw [D_coord,ite_eq_right hi,zero_mul])]
  by_cases h : e = l
  · subst l
    rw [ite_eq_left rfl]
    ext1 U
    have k := congrArg Complex.ofReal (color_contraction a b (reprQ (U e)) (repr_unit _))
    simp only [Fin.sum_univ_three,Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_mul] at k
    simp [Fin.sum_univ_three,D_coord,edgeOf,Complex.real_smul,coord_eval]
    linear_combination k / 4
  · simp [h,D_coord,edgeOf]

end KSVacuum.Physical.Test
