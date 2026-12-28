import KSVacuum.PolarBasis

/-!
# Norm error of the polar replacement

No dimension loss occurs in the passage from uniformly almost
isometric projected columns to an exact isometry.
-/

noncomputable section
open Module LinearMap Finset
open scoped InnerProductSpace
namespace KSVacuum.Initialization.Polar

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  (A : E →ₗ[ℂ] F) {δ : ℝ}

def linear : E →ₗ[ℂ] F where
  toFun x := ∑ i, (right A).repr x i • left A i
  map_add' x y := by simp [add_smul,sum_add_distrib]
  map_smul' c x := by simp [smul_sum,mul_smul]

def isometry (h : Near A δ) (hd : δ < 1) : E →ₗᵢ[ℂ] F :=
  (linear A).isometryOfInner fun x y => by
    have e := synthesis_inner (Near.columns A h hd)
      ((right A).repr x).ofLp ((right A).repr y).ofLp
    rw [← PiLp.inner_apply,(right A).repr.inner_map_map] at e
    exact e

theorem difference (h : Near A δ) (hd : δ < 1) (x : E) :
    A x - isometry A h hd x =
      ∑ i, (((right A).repr x i) * ((singular A i:ℂ) - 1)) • left A i := by
  change _ - (∑ i, (right A).repr x i • left A i) = _
  nth_rw 1 [← (right A).sum_repr x]
  rw [map_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [map_smul,Near.factor A i h hd,smul_smul,mul_sub,mul_one,sub_smul]

theorem error (h : Near A δ) (h0 : 0 ≤ δ) (hd : δ < 1) (x : E) :
    ‖A x - isometry A h hd x‖ ≤ δ*‖x‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [difference,synthesis_sq (Near.columns A h hd),mul_pow,
    ← (right A).sum_sq_norm_inner_right x,mul_sum]
  apply sum_le_sum
  intro i _
  rw [norm_mul,(right A).repr_apply_apply,mul_pow,mul_comm,
    ← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  gcongr
  exact Near.interval A i h

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem replace (f : E →ₗᵢ[ℂ] H) (g : F →ₗᵢ[ℂ] H) (h0 : 0 ≤ δ) (hd : δ < 1)
    (h : ∀ x, ‖f x - g (A x)‖ ≤ δ*‖x‖) :
    ∃ U : E →ₗᵢ[ℂ] F, ∀ x, ‖f x - g (U x)‖ ≤ 2*δ*‖x‖ := by
  have a : Near A δ := by
    intro x
    rw [← g.norm_map (A x),← f.norm_map x,abs_sub_comm,f.norm_map x]
    have t := abs_norm_sub_norm_le (f x) (g (A x))
    rw [f.norm_map] at t
    exact t.trans (h x)
  refine ⟨isometry A a hd,fun x => ?_⟩
  apply (norm_sub_le_norm_sub_add_norm_sub _ (g (A x)) _).trans
  rw [← map_sub,g.norm_map]
  linarith only [h x,error A a h0 hd x]

end KSVacuum.Initialization.Polar
