import KSVacuum.ControlledSum

/-!
# Square-root preparation and linear combinations of unitaries

For nonnegative weights summing to two, selection between the prepared
states has block one half of the weighted sum.
-/

noncomputable section
open Finset
open scoped InnerProductSpace
namespace KSVacuum.LCU

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {ι : Type} [Fintype ι]

def combine (w : ι → ℝ) (u : ι → E →L[ℂ] E) :=
  ∑ i, (w i:ℂ) • u i

def prepare (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (w : ι → ℝ) : E →ₗ[ℂ] Work ι E where
  toFun v := WithLp.toLp 2 fun i => (Real.sqrt (w i/2):ℂ) • v
  map_add' _ _ := by ext i; exact smul_add _ _ _
  map_smul' _ _ := by ext i; exact smul_comm _ _ _

omit [CompleteSpace E] in
theorem prepare_at (w : ι → ℝ) (v : E) (i : ι) :
    prepare E w v i = (Real.sqrt (w i/2):ℂ) • v := rfl

theorem root_sq {x : ℝ} (hx : 0 ≤ x) : (Real.sqrt (x/2):ℂ) * (Real.sqrt (x/2):ℂ) =
    (x:ℂ)/2 := by
  rw [← Complex.ofReal_mul,Real.mul_self_sqrt (by positivity)]
  push_cast
  rfl

omit [CompleteSpace E] in
theorem pair {w : ι → ℝ} (h : ∀ i, 0 ≤ w i) (v z : E) (i : ι) :
    ⟪prepare E w v i,prepare E w z i⟫_ℂ = ((w i:ℂ)/2) * ⟪v,z⟫_ℂ := by
  rw [prepare_at,prepare_at,inner_smul_left,inner_smul_right,Complex.conj_ofReal,
    ← mul_assoc,root_sq (h _)]

def embed (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {w : ι → ℝ} (h : ∀ i, 0 ≤ w i) (e : ∑ i, w i = 2) : E →ₗᵢ[ℂ] Work ι E :=
  (prepare E w).isometryOfInner fun v z => by
    rw [PiLp.inner_apply]
    simp_rw [pair h,← sum_mul,← sum_div,← Complex.ofReal_sum,e]
    norm_num

variable [FiniteDimensional ℂ E]

theorem weighted_block {w : ι → ℝ} (h : ∀ i, 0 ≤ w i) (e : ∑ i, w i = 2)
    (u : ι → E →L[ℂ] E) :
    sandwich (embed E h e) (select u) = (1/2:ℂ) • combine w u := by
  ext1 z
  apply ext_inner_left ℂ
  intro v
  rw [sandwich_right,PiLp.inner_apply,combine,smul_apply,inner_smul_right,
    sum_apply,inner_sum,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [select_at,smul_apply,inner_smul_right]
  change ⟪prepare E w v i,u i (prepare E w z i)⟫_ℂ = _
  rw [prepare_at,prepare_at,map_smul,inner_smul_left,inner_smul_right,Complex.conj_ofReal,
    ← mul_assoc,root_sq (h _)]
  ring

omit [FiniteDimensional ℂ E] in
theorem combination_bound {w : ι → ℝ} (h : ∀ i, 0 ≤ w i) {u : ι → E →L[ℂ] E}
    (q : ∀ i, u i ∈ unitary (E →L[ℂ] E)) : ‖combine w u‖ ≤ ∑ i, w i := by
  apply (norm_sum_le _ _).trans
  refine sum_le_sum fun i _ => ?_
  rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (h _)]
  exact mul_le_of_le_one_right (h _) (CStarRing.norm_le_one_of_mem_unitary (q i))

end KSVacuum.LCU
