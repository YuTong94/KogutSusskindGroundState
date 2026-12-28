import KSVacuum.PlaquetteKinetic
import KSVacuum.CompressedPath

/-!
# The explicit kinetic trial space in a compression

Only membership of two particular waves in the image of the encoding
is needed. The dimension and the variational ceiling follow.
-/

noncomputable section
open Module
open scoped InnerProductSpace
namespace KSVacuum.Physical

variable {N m : ℕ} {hn : 0 < N} {hm : 1 < m} {hN : 2 ≤ N}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {U : E →ₗᵢ[ℂ] States hn .physical}

theorem trial_norm (a : ℂ) :
    ‖loop hn hN‖^2 ≤ ‖a • constant hn + loop hn hN‖^2 := by
  have e : ⟪a • constant hn,loop hn hN⟫_ℂ = 0 := by
    erw [inner_smul_left (𝕜 := ℂ) (constant hn) (loop hn hN) a,loop_orthogonal,mul_zero]
  rw [sq,sq,norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ e]
  exact le_add_of_nonneg_left (by positivity)

theorem trial_energy (a : ℂ) :
    casimir (a • constant hn + loop hn hN) = 3 * ‖loop hn hN‖^2 := by
  rw [← loop_energy]
  simp only [casimir,map_add,map_smul,constant_d,smul_zero,zero_add]

structure Trials (U : E →ₗᵢ[ℂ] States hn .physical) (hN : 2 ≤ N) where
  c : E
  l : E
  constant_eq : U c = constant hn
  loop_eq : U l = loop hn hN

namespace Trials

variable (p : Trials U hN)

theorem c_unit : ‖p.c‖ = 1 := by rw [← U.norm_map,p.constant_eq,constant_norm]

theorem l_nonzero : p.l ≠ 0 := by
  intro h
  have e := p.loop_eq
  rw [h,map_zero] at e
  exact loop_nonzero hN e.symm

theorem orthogonal : ⟪p.c,p.l⟫_ℂ = 0 := by
  rw [← U.inner_map_map,p.constant_eq,p.loop_eq,loop_orthogonal]

include p

theorem dimension [FiniteDimensional ℂ E] : 2 ≤ finrank ℂ E := by
  have h : LinearIndependent ℂ ![p.c,p.l] := by
    rw [linearIndependent_fin2]
    refine ⟨p.l_nonzero,fun a ha => ?_⟩
    have h₁ := congrArg (inner ℂ p.c) (show a • p.l = p.c from ha)
    rw [inner_smul_right,p.orthogonal,mul_zero,inner_self_eq_norm_sq_to_K,p.c_unit] at h₁
    norm_num at h₁
  simpa using h.fintype_card_le_finrank

theorem low : LowTrial U := by
  intro w
  by_cases hc : ⟪w,p.c⟫_ℂ = 0
  · exact ⟨p.c,by rw [p.c_unit]; norm_num,hc,by rw [p.constant_eq,constant_energy]; positivity⟩
  let a := -⟪w,p.l⟫_ℂ / ⟪w,p.c⟫_ℂ
  have hn' : ‖loop hn hN‖^2 ≤ ‖a • p.c + p.l‖^2 := by
    rw [← U.norm_map,map_add,map_smul,p.constant_eq,p.loop_eq]
    exact trial_norm _
  refine ⟨a • p.c + p.l,(pow_pos (norm_pos_iff.mpr (loop_nonzero hN)) _).trans_le hn',?_,?_⟩
  · rw [inner_add_right,inner_smul_right,show a * ⟪w,p.c⟫_ℂ = -⟪w,p.l⟫_ℂ from
      div_mul_cancel₀ _ hc,neg_add_cancel]
  · rw [map_add,map_smul,p.constant_eq,p.loop_eq,trial_energy]
    exact mul_le_mul_of_nonneg_left hn' (by norm_num)

end Trials

variable {X g J ν x₀ x u : ℝ}

theorem common_space [FiniteDimensional ℂ E] (d : AnalyticData hm X) (n : Size N)
    (p : PathBound hm X g) {U : E →ₗᵢ[ℂ] States n.pos .physical}
    (f : SpinFloor U J) (q : Trials U (by have := n.four; omega)) (hx₀ : 0 < x₀)
    (hν : 0 < ν) (hν' : ν ≤ 1)
    (hJ : budget N x₀ + 3*X/2 ≤ threshold N x₀ J (compressionError g ν))
    (hx : x₀ ≤ x) (hx' : x ≤ X) (hu : 0 ≤ u) (hu' : u ≤ 1)
    (path : u = 1 ∨ x = X) : g/2 ≤ Variational.gap (energy U hm x u) :=
  compressed_path d n p f q.low q.dimension hx₀ hν hν' hJ hx hx' hu hu' path

end KSVacuum.Physical
