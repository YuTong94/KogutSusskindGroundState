import KSVacuum.InitialCovariance

/-!
# Regression on any previously prepared coordinates

Solve the normal equations on their span. The Schur complement is
the covariance energy of the residual, so the same spectral interval
works for every conditional variance.
-/

noncomputable section
open scoped InnerProductSpace
namespace KSVacuum.Initialization

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {T : E →ₗ[ℝ] E} {l u : ℝ} {V : Submodule ℝ E} {e a : E}

structure Regression (T : E →ₗ[ℝ] E) (V : Submodule ℝ E) (e a : E) : Prop where
  belongs : a ∈ V
  normal : T (e-a) ∈ Vᗮ

def variance (T : E →ₗ[ℝ] E) (e a : E) := ⟪e-a,T (e-a)⟫_ℝ

theorem Range.nonneg (h : Range T l u) (z : E) : 0 ≤ ⟪z,T z⟫_ℝ :=
  (mul_nonneg h.pos.le (sq_nonneg _)).trans (h.lower z)

theorem Range.zero (h : Range T l u) {z : E} (k : ⟪z,T z⟫_ℝ = 0) : z = 0 := by
  by_contra e
  exact (lt_irrefl (0:ℝ)) ((mul_pos h.pos (sq_pos_of_pos (norm_pos_iff.mpr e))).trans_le
    ((h.lower z).trans_eq k))

theorem Range.regression [FiniteDimensional ℝ E] (h : Range T l u)
    (V : Submodule ℝ E) (e : E) : ∃! a, Regression T V e a := by
  let M := V.orthogonalProjectionOnto.toLinearMap.comp (T.comp V.subtype)
  have pair (x y : V) : ⟪x,M y⟫_ℝ = ⟪x.val,T y.val⟫_ℝ :=
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left x (T y.val)
  have inj : Function.Injective M := by
    apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    apply Subtype.ext
    exact h.zero (z := z.val) (by rw [← pair,hz,inner_zero_right])
  have surj : Function.Surjective M := LinearMap.injective_iff_surjective.mp inj
  obtain ⟨x,hx⟩ := surj (V.orthogonalProjectionOnto (T e))
  have ortho : T (e-x.val) ∈ Vᗮ := by
    rw [Submodule.mem_orthogonal]
    intro v hv
    have k := pair ⟨v,hv⟩ x
    rw [hx,Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left] at k
    rw [map_sub,inner_sub_right,show ⟪v,T e⟫_ℝ = ⟪v,T x.val⟫_ℝ from k,sub_self]
  refine ⟨x.val,⟨x.property,ortho⟩,?_⟩
  intro b hb
  apply sub_eq_zero.mp
  apply h.zero
  have k := V.sub_mem hb.belongs x.property
  have t := (Submodule.mem_orthogonal V _).mp hb.normal _ k
  have r := (Submodule.mem_orthogonal V _).mp ortho _ k
  rw [show T (b-x.val) = T (e-x.val)-T (e-b) by rw [← map_sub]; congr 1; abel,
    inner_sub_right,r,t,sub_zero]

theorem Regression.split (r : Regression T V e a) (h : Range T l u) :
    ⟪e,T e⟫_ℝ = variance T e a + ⟪a,T a⟫_ℝ := by
  have q := (Submodule.mem_orthogonal _ _).mp r.normal _ r.belongs
  have w : ⟪e-a,T a⟫_ℝ = 0 := by rw [← h.symm,real_inner_comm,q]
  calc
    _ = ⟪(e-a)+a,T ((e-a)+a)⟫_ℝ := by rw [sub_add_cancel]
    _ = _ := by rw [map_add,inner_add_left,inner_add_right,inner_add_right,q,w,add_zero,zero_add,variance]

theorem Regression.schur (r : Regression T V e a) (h : Range T l u)
    (he : ‖e‖ = 1) (ho : e ∈ Vᗮ) :
    l ≤ variance T e a ∧ variance T e a ≤ u ∧ ‖a‖^2 ≤ u/l := by
  have b : ⟪e,T e⟫_ℝ ≤ u := (h.upper e).trans_eq (by rw [he,one_pow,mul_one])
  rw [r.split h] at b
  have q : 1 ≤ ‖e-a‖^2 := by
    have k := (Submodule.mem_orthogonal V _).mp ho _ r.belongs
    rw [norm_sub_sq_real,real_inner_comm,k,he]
    linarith [sq_nonneg ‖a‖]
  have t : l ≤ variance T e a :=
    (le_mul_of_one_le_right h.pos.le q).trans (h.lower _)
  have d := h.pos
  refine ⟨t,by linarith [h.nonneg a],(le_div_iff₀' h.pos).mpr ?_⟩
  linarith only [h.lower a,b,t,d]

theorem Regression.mean_change (r : Regression T V e a) (h : Range T l u)
    (he : ‖e‖ = 1) (ho : e ∈ Vᗮ) (x y : E) :
    |⟪a,x⟫_ℝ-⟪a,y⟫_ℝ| ≤ Real.sqrt (u/l) * ‖x-y‖ := by
  rw [← inner_sub_right,← Real.norm_eq_abs]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
    (Real.le_sqrt_of_sq_le (r.schur h he ho).2.2) (norm_nonneg _))

end KSVacuum.Initialization
