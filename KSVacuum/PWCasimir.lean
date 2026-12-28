import KSVacuum.PWTriangular

/-!
# The lattice Casimir is the sum of the labeled spin energies
-/

noncomputable section
open Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical.PW
open Haar

set_option maxRecDepth 8000

open Tensor Test Quadrature Poly
variable {N n : ℕ} {hn : 0 < N}

theorem action_pair (hn : 0 < N) (i j : Multi N n) :
    ⟪action hn i,state hn j⟫_ℂ = (energy i:ℂ)*⟪state hn i,state hn j⟫_ℂ := by
  rcases le_total (total j) (total i) with h|h
  · exact upper_pair hn i j h
  by_cases e : i = j
  · exact upper_pair hn i j (by rw [e])
  have z : ⟪state hn j,state hn i⟫_ℂ = 0 := (Tensor.ortho hn n).2 (Ne.symm e)
  have k := upper_pair hn j i h
  rw [z,mul_zero] at k
  rw [show ⟪state hn i,state hn j⟫_ℂ = 0 from (Tensor.ortho hn n).2 e,mul_zero]
  change ⟪kinetic (embed hn .full n) (state hn i),state hn j⟫_ℂ = _
  rw [kinetic_symmetric,← inner_conj_symm]
  change conj ⟪action hn j,state hn i⟫_ℂ = 0
  rw [k,map_zero]

theorem kinetic_state (hn : 0 < N) (i : Multi N n) :
    kinetic (embed hn .full n) (state hn i) = (energy i:ℂ) • state hn i := by
  apply (fullBasis hn n).repr.injective
  ext j : 1
  rw [OrthonormalBasis.repr_apply_apply,OrthonormalBasis.repr_apply_apply,fullBasis_apply,
    ← inner_conj_symm]
  change conj ⟪action hn i,state hn j⟫_ℂ = _
  rw [action_pair,map_mul,Complex.conj_ofReal,inner_conj_symm]
  exact (inner_smul_right _ _ _).symm

theorem kinetic_basis (hn : 0 < N) (i : Multi N n) :
    kinetic (embed hn .full n) (fullBasis hn n i) =
      (∑ e, ((profile i e:ℂ)*((profile i e:ℂ)+2)/4)) • fullBasis hn n i := by
  rw [fullBasis_apply,kinetic_state,energy,Complex.ofReal_sum]
  simp only [Test.weight,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_add,
    Complex.ofReal_natCast,Complex.ofReal_ofNat]

theorem electric_state (hn : 0 < N) (i : Multi N n) (v : States hn .full) :
    electric v (embed hn .full n (state hn i)) = (energy i:ℂ)*⟪v.val,(state hn i).val⟫_ℂ := by
  obtain ⟨z,hz,h⟩ := Poly.repr (v := embed hn .full n (state hn i)) (state hn i).property.1
  let u : band hn .full n := ⟨z,hz,smooth_of_mem hn hz⟩
  have m : u = (energy i:ℂ) • state hn i := by
    refine ext_inner_left ℂ fun w => ?_
    rw [← kinetic_state,kinetic_pair,h]
    rfl
  have k := congrArg Subtype.val m
  change z = (energy i:ℂ) • (state hn i).val at k
  rw [h,k,inner_smul_right]

theorem casimir_state (hn : 0 < N) (i : Multi N n) :
    casimir (embed hn .full n (state hn i)) = energy i := by
  apply Complex.ofReal_injective
  rw [← kinetic_form,kinetic_state]
  erw [inner_smul_right (𝕜 := ℂ) (state hn i) (state hn i),inner_self_eq_norm_sq_to_K,
    (Tensor.ortho hn n).1 i]
  simp

end KSVacuum.Physical.PW
