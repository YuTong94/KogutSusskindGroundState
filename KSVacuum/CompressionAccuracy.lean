import KSVacuum.SamplingDiagonal

/-!
# From a uniform polynomial approximation to the operator estimate

For a multiplier on product Haar space, the successful block uses the
values of the original function. A polynomial approximant only enters
the proof. The two uniform errors add, giving the factor two.
-/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace KSVacuum.Quadrature
open Physical Physical.Poly Physical.Test Haar
attribute [local instance] Physical.complete

variable {N d n k : ℕ} {hn : 0 < N} {j : Sector} {η : ℝ}
  {z : Config N → ℂ} {A : Hilbert N →L[ℂ] Hilbert N} {g : Functions N}

def Realizes (A : Hilbert N →L[ℂ] Hilbert N) (z : Config N → ℂ) :=
  ∀ v, ⇑(A v) =ᵐ[law N] fun U => z U * v U

theorem Realizes.approx (a : Realizes A z) (b : ∀ U, ‖z U - g U‖ ≤ η)
    (w : band hn j n) :
    ‖wave N (g * recover w) - A w.val‖ ≤ η * ‖w‖ := by
  change _ ≤ η * ‖w.val‖
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  have e := wave_value (recover w)
  rw [recover_wave] at e
  filter_upwards [Lp.coeFn_sub (wave N (g * recover w)) (A w.val),
    wave_value (g * recover w),e,a w.val] with U hu hv hw ha
  rw [hu,Pi.sub_apply,hv,mul_apply,ha,hw,← sub_mul,norm_mul,norm_sub_rev]
  exact mul_le_mul_of_nonneg_right (b U) (norm_nonneg _)

namespace Rule
variable (R : Rule d)

theorem accuracy (h : n+n ≤ d) (hk : k+n+n ≤ d) (hg : g ∈ cut N k)
    (hη : 0 ≤ η) (a : Realizes A z) (b : ∀ U, ‖z U-g U‖ ≤ η) (j : Sector) (hn : 0 < N) :
    ‖sandwich (R.isometry hn j h) (R.diag z) -
      sandwich (inclusion (embed hn j n)) A‖ ≤ 2*η := by
  rw [two_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub
    (sandwich (R.isometry hn j h) (R.diag z))
    (sandwich (R.isometry hn j h) (R.diag g)) (sandwich (inclusion (embed hn j n)) A)).trans ?_
  apply add_le_add
  · apply (sandwich_lipschitz (R.isometry hn j h) (R.diag z) (R.diag g)).trans
    exact diagonal_diff (z := fun i => z (R.config i)) (y := fun i => g (R.config i))
      hη (fun i => b (R.config i))
  apply ContinuousLinearMap.opNorm_le_of_re_inner_le hη
  intro w v hw hv
  rw [inner_re_symm,sub_apply,inner_sub_right,R.exact_pair h hk hg,sandwich_right]
  change RCLike.re (⟪v.val,wave N (g * recover w)⟫_ℂ - ⟪v.val,A w.val⟫_ℂ) ≤ _
  rw [← inner_sub_right]
  apply (RCLike.re_le_norm _).trans
  apply (norm_inner_le_norm _ _).trans
  change ‖v‖ * _ ≤ _
  rw [hv,one_mul]
  simpa only [hw,mul_one] using a.approx b w

end Rule
end KSVacuum.Quadrature
