import KSVacuum.GroundTrack

/-!
# Ground lines of the actual compressed Hamiltonians

Fix a vector at each pair of parameters using the finite spectral
theorem. Both ramps then use exactly the same vector at their joint.
-/

noncomputable section
open Module Set
open scoped InnerProductSpace
namespace KSVacuum.Physical.Ramp
open Adiabatic

variable {N m n S : ℕ} {hn : 0 < N} {j : Sector}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  (U : E →ₗᵢ[ℂ] States hn j) (hm : 1 < m) (hd : 2 ≤ finrank ℂ E)
  {a X x u g : ℝ}

def bottom (x u : ℝ) := Variational.first (energy U hm x u)
def vector (x u : ℝ) := (compressed_levels U hm x u hd).choose.ground

theorem vector_unit (x u : ℝ) : ‖vector U hm hd x u‖ = 1 :=
  (compressed_levels U hm x u hd).choose.unit

theorem ground (gap : g ≤ Variational.gap (energy U hm x u)) :
    IsGround (H U hm x u) (bottom U hm x u) g (vector U hm hd x u) := by
  let q := (compressed_levels U hm x u hd).choose
  obtain ⟨e,h,_⟩ := (compressed_levels U hm x u hd).choose_spec
  have k (z : E) : (⟪z,H U hm x u z⟫_ℂ).re = q.form z := by
    rw [H_apply,compressed_form,Complex.ofReal_re]
    exact (congrFun e _).symm
  refine ⟨q.unit,?_,?_,?_,?_⟩
  · intro v w
    rw [ContinuousLinearMap.coe_coe,H_apply,H_apply]
    exact compressed_symmetric _ _ _ _ _ _
  · rw [H_apply]
    exact h
  · intro z
    rw [k]
    exact q.first z
  · intro z hz
    rw [k]
    apply le_trans _ (q.higher hz)
    exact mul_le_mul_of_nonneg_right (by unfold bottom; unfold Variational.gap at gap; linarith only [gap])
      (sq_nonneg _)

def up (a X t : ℝ) := H U hm (affine a X t) 1
def down (X t : ℝ) := H U hm X (1-t)

theorem up_data (ha : 0 < a) (h : a ≤ X) :
    RampData (up U hm a X) (firstV U hm a X) (X/a) (2*X/a^2*(8*(N:ℝ)^4+16))
      (4*X^2/a^3*(8*(N:ℝ)^4+16)) := by
  constructor
  · intro t ht
    exact ⟨rate a X t,rate_bound ha h ht,
      (relative_first U hm (ha.trans_le (affine_range h ht).1)).hasDerivWithinAt⟩
  · intro t ht
    obtain ⟨e,f⟩ := first_bounds U hm ha h ht
    exact ⟨e,_,(firstV_deriv U hm (ha.trans_le (affine_range h ht).1)).hasDerivWithinAt,f⟩

theorem down_data (hx : 0 < X) :
    RampData (down U hm X) (fun _ => secondV U hm X) 0 (16/X) 0 := by
  constructor
  · exact fun t _ => ⟨0,(by simp),(relative_second U hm X t).hasDerivWithinAt⟩
  · exact fun t _ => ⟨second_bound U hm hx,0,hasDerivWithinAt_const _ _ _,(by simp)⟩

set_option maxRecDepth 4000 in
theorem up_scheduled (hX : 0 < X) (hS : 2 ≤ S) (hN : N ≤ S) :
    RampData (up U hm (initial X S) X) (firstV U hm (initial X S) X)
      (X * D X * (S:ℝ)^128) (48 * X * (D X)^2 * (S:ℝ)^260)
      (96 * X^2 * (D X)^3 * (S:ℝ)^388) := by
  obtain ⟨ha,k⟩ := initial_range hX hS
  have h := k.trans (half_le_self hX.le)
  constructor
  · intro t ht
    exact ⟨_,(scheduled_bounds U hm hX hS hN ht).1,
      (relative_first U hm (ha.trans_le (affine_range h ht).1)).hasDerivWithinAt⟩
  · intro t ht
    obtain ⟨_,e,f⟩ := scheduled_bounds U hm hX hS hN ht
    exact ⟨e,_,(firstV_deriv U hm (ha.trans_le (affine_range h ht).1)).hasDerivWithinAt,f⟩

end KSVacuum.Physical.Ramp
