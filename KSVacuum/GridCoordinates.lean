import KSVacuum.BernsteinSampling
import KSVacuum.LinkQuadrature
import KSVacuum.PinLipschitz

/-!
# Affine embedding of quaternion configurations in the cube

Every field point is within twice the sum of the coordinate differences.
This weaker norm estimate suffices with the proposed degree.
-/

noncomputable section
open Finset
open scoped unitInterval Quaternion InnerProductSpace
namespace KSVacuum.Quadrature
open Physical Physical.Test Haar

variable {N : ℕ}

theorem frame_norm (i : Fin 4) : ‖frame4 i‖ = 1 := by
  have e : ‖frame4 i‖^2 = 1 := by
    rw [← real_inner_self_eq_norm_sq,Quaternion.inner_def]
    fin_cases i <;> norm_num [frame4]
  nlinarith [norm_nonneg (frame4 i)]

theorem position_bound (i : Fin 4) (q : GroupQ) : |position i q| ≤ 1 := by
  unfold position
  rw [← Real.norm_eq_abs]
  exact (norm_inner_le_norm _ _).trans_eq (by rw [frame_norm,repr_unit,one_mul])

def cube (U : Config N) (t : Position N) : I :=
  ⟨(1+position t.2 (U t.1))/2,by
    have h := abs_le.mp (position_bound t.2 (U t.1))
    constructor <;> linarith⟩

theorem cube_continuous (t : Position N) : Continuous (fun U : Config N => (cube U t:ℝ)) :=
  (continuous_const (y := (1:ℝ)) |>.add
    ((continuous_const (y := frame4 t.2)).inner (𝕜 := ℝ)
      ((show Continuous reprQ from continuous_subtypeVal).comp (continuous_apply t.1)))).div_const 2

theorem delta (q : ℍ) : ‖q‖ ≤ ∑ i, |⟪frame4 i,q⟫_ℝ| := by
  apply le_of_sq_le_sq _ (sum_nonneg fun _ _ => abs_nonneg _)
  rw [← real_inner_self_eq_norm_sq,expand4]
  apply le_trans _ (sum_sq_le_sq_sum_of_nonneg (fun _ _ => abs_nonneg _))
  apply sum_le_sum
  intro i _
  rw [real_inner_comm q (frame4 i),sq_abs,sq]

theorem link_difference (U V : Config N) (e : Edge N) :
    ‖reprQ (U e) - reprQ (V e)‖ ≤ 2*deviation (cube U) (cube V) := by
  apply (delta _).trans
  rw [deviation,Fintype.sum_prod_type]
  apply le_trans _ (mul_le_mul_of_nonneg_left (single_le_sum
    (f := fun a : Edge N => ∑ i : Fin 4, |(cube U (a,i):ℝ)-cube V (a,i)|)
    (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ e)) (by norm_num : (0:ℝ) ≤ 2))
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [inner_sub_right,← abs_of_pos (by norm_num : (0:ℝ) < 2),← abs_mul]
  apply le_of_eq
  congr 1
  simp only [cube,position]
  ring

theorem fields_near (hn : 0 < N) (U V : Config N) :
    Near (field hn U) (field hn V) (2*deviation (cube U) (cube V)) :=
  ⟨(unitary hn U).ball,(unitary hn V).ball,fun _ _ => link_difference U V _⟩

theorem position_card (N : ℕ) : Fintype.card (Position N) = 8*N^2 := by
  simp only [Position,Edge,Fintype.card_prod,Sites,Fintype.card_fin,
    show Fintype.card Axis = 2 by decide]
  ring

end KSVacuum.Quadrature
