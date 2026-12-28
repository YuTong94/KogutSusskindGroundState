import KSVacuum.SlabFactor

/-!
# Orthogonal splitting with simultaneous low-frequency derivative and high-frequency mass control
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab

variable {x y p c t : ℝ}
open scoped ComplexConjugate

variable {k m N : ℕ} [NeZero N]

theorem splitting (hc : 0 < c) (ht : t ∈ Set.Icc (-1:ℝ) 1) (k : ℕ) (D : ℂ)
    (Y : Channels N) :
    ∃ (v : CPlane N) (T U V : Channels N),
      Y = T + gradient k D v ∧ T = U + V ∧ volume U ≤ volume T ∧
      (∀ w, volume T ≤ volume (T + gradient k D w)) ∧
      variation k U + volume V ≤ 2 * scale c * volume (factor k D c t N Y) := by
  let q : Modes N := symbol k D
  let z := modes N Y
  let v := (spectrum N).symm fun i j => potential (q i j) (z i j)
  let T := (modes N).symm fun i j => transverse (q i j) (z i j)
  let U := (modes N).symm fun i j => low (q i j) (z i j)
  let V := (modes N).symm fun i j => high (q i j) (z i j)
  have hv : spectrum N v = fun i j => potential (q i j) (z i j) :=
    LinearEquiv.apply_symm_apply _ _
  have hT : modes N T = fun i j => transverse (q i j) (z i j) :=
    LinearEquiv.apply_symm_apply _ _
  have hU : modes N U = fun i j => low (q i j) (z i j) :=
    LinearEquiv.apply_symm_apply _ _
  have hV : modes N V = fun i j => high (q i j) (z i j) :=
    LinearEquiv.apply_symm_apply _ _
  have hn := NeZero.pos N
  have hp : 0 < (N:ℝ)^2 := by positivity
  refine ⟨v,T,U,V,?_,?_,?_,?_,?_⟩
  · apply (modes N).injective
    funext i j
    rw [modes_add,modes_gradient,hT,hv]
    exact (sub_add_cancel (z i j) _).symm
  · apply (modes N).injective
    funext i j
    rw [modes_add,hT,hU,hV]
    exact (add_sub_cancel _ _).symm
  · apply le_of_mul_le_mul_left _ hp
    rw [← modes_size,← modes_size,hU,hT]
    exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => low_contract _ _
  · intro w
    apply le_of_mul_le_mul_left _ hp
    rw [← modes_size,← modes_size]
    simp only [modes_add,modes_gradient,hT]
    exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => transverse_orth _ _ _
  apply le_of_mul_le_mul_left _ hp
  rw [mul_add,← modes_variation k D,← modes_size,hU,hV,mul_left_comm _ (2*scale c),
    ← factor_sum hc ht,← sum_add_distrib,mul_sum]
  apply sum_le_sum
  intro i _
  rw [← sum_add_distrib,mul_sum]
  exact sum_le_sum fun _ _ => split_bound hc ht _ _

end KSVacuum.Uneven.Slab
