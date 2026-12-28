import KSVacuum.LinkSubstitution

/-!
# A single-link function inside the many-link spin cutoff

The full orthogonal projection restricted to a single factor is exactly
the one-link polynomial projection. All unused edges are in spin zero.
-/

noncomputable section
open MeasureTheory Finset
open scoped InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical.Tensor
open Haar Poly Test

variable {N n : ℕ} (e : Edge N)

def liftOne : Single →ₗᵢ[ℂ] Hilbert N :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (measurePreserving_eval (fun _ : Edge N => probability) e)

theorem lift_value (u : Single) : ⇑(liftOne e u) =ᵐ[law N] fun U => u (U e) :=
  Lp.coeFn_compMeasurePreserving u (measurePreserving_eval (fun _ : Edge N => probability) e)

theorem lift_mem {u : Single} (h : u ∈ subspace n) : liftOne e u ∈ space N n := by
  obtain ⟨f,hf,rfl⟩ := h
  have a : liftOne e (toWave f) = wave N (substitute (project e) f) := by
    apply Lp.ext
    have k : ⇑(toWave f) =ᵐ[probability] f := ContinuousMap.coeFn_toLp _ _
    have t := (measurePreserving_eval (fun _ : Edge N => probability) e).quasiMeasurePreserving.ae_eq_comp k
    filter_upwards [lift_value e (toWave f),t,wave_value (substitute (project e) f)] with U l b a
    rw [l,a]
    exact b
  change liftOne e (toWave f) ∈ _
  rw [a]
  apply of_cut
  simpa using (edge_degree e).substitution hf

theorem mixed_zero {u : Single} (h : u ∈ (subspace n)ᗮ) (i : Multi N n) :
    ⟪wave N (psi i),liftOne e u⟫_ℂ = 0 := by
  let f := fun (a : Edge N) (q : GroupQ) =>
    (if a = e then u q else 1) * conj (phi (i a) q)
  rw [L2.inner_def]
  calc
    _ = ∫ U, ∏ a, f a (U a) ∂law N := by
      apply integral_congr_ae
      filter_upwards [wave_value (psi i),lift_value e u] with U a b
      rw [a,b,RCLike.inner_apply,psi_apply,map_prod]
      simp only [f,prod_mul_distrib]
      simp
    _ = ∏ a, ∫ q, f a q ∂probability :=
      integral_fintype_prod_eq_prod (E := fun _ : Edge N => GroupQ) f
    _ = 0 := by
      apply prod_eq_zero (mem_univ e)
      have t : toWave (phi (i e)) ∈ subspace n := ⟨_,phi_mem _,rfl⟩
      rw [← Submodule.inner_right_of_mem_orthogonal t h,L2.inner_def]
      apply integral_congr_ae
      filter_upwards [show ⇑(toWave (phi (i e))) =ᵐ[probability] phi (i e)
        from ContinuousMap.coeFn_toLp _ _] with q hq
      simp [f,hq,RCLike.inner_apply]

theorem lift_perp {u : Single} (h : u ∈ (subspace n)ᗮ) :
    liftOne e u ∈ (space N n)ᗮ := by
  rw [Submodule.mem_orthogonal]
  rintro _ ⟨f,hf,rfl⟩
  change ⟪wave N f,liftOne e u⟫_ℂ = 0
  have k := psi_span N n hf
  clear hf
  induction k using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i,rfl⟩ := hy
    exact mixed_zero e h i
  | zero => rw [map_zero,inner_zero_left]
  | add _ _ _ _ ha hb => rw [map_add,inner_add_left,ha,hb,zero_add]
  | smul _ _ _ ha => rw [map_smul,inner_smul_left,ha,mul_zero]

theorem one_projection (u : Single) (n : ℕ) :
    liftOne e ((subspace n).starProjection u) = (space N n).starProjection (liftOne e u) := by
  symm
  apply Submodule.eq_starProjection_of_mem_orthogonal
  · exact lift_mem _ ((subspace n).orthogonalProjectionOnto u).property
  rw [← map_sub]
  exact lift_perp _ (Submodule.sub_starProjection_mem_orthogonal _)

end KSVacuum.Physical.Tensor
