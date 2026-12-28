import KSVacuum.EdgeDensity
import KSVacuum.CommonEndpoints

/-!
# Cancellation of the ground-energy shift in the two endpoint identities
-/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal
namespace KSVacuum.Physical
open Haar Transfer Bands TimeRing

variable {N m n k : ℕ} {x x₀ X δ t A : ℝ} {hm : 1 < m} {w : Costs}

namespace Problem
variable (p : Problem N m) (ht : 0 < t)

variable (u : Retention (Config N))

theorem shifted_slice (B : Set (Config N)) :
    ∀ᵐ U ∂law N, (∫ V in B, (p.kept ht u).rows.full U V ^ 2 ∂law N) =
      exp (2*t/p.x*p.level 0) *
        ∫ V in B, p.kernel (div_pos ht p.hx) U V ^ 2 ∂law N := by
  filter_upwards [p.kept_value ht u] with U e
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae e] with V h
  rw [h,mul_pow,sq (exp _),← exp_add]
  congr 2
  ring

theorem pair_normalized (A B : Set (Config N)) :
    (p.kept ht u).rows.joint A B / p.spectrum.Q (2*t/p.x) =
      (p.pairLaw (div_pos ht p.hx)).real (A ×ˢ B) / p.spectrum.Z (2*t/p.x) := by
  have e := integral_congr_ae (ae_restrict_of_ae (s := A) (p.shifted_slice ht u B))
  rw [integral_const_mul] at e
  rw [Rows.joint,e,HeatSpectrum.Q_eq,p.pair_rectangle]
  exact mul_div_mul_left _ _ (exp_pos _).ne'

theorem kept_norm :
    ∀ᵐ U ∂law N, ‖(p.kept ht u).rows.good U‖^2 = exp (2*t/p.x*p.level 0) *
      (‖p.kernel (div_pos ht p.hx) U‖^2 * u.w U ^ 2) := by
  have z := p.shifted_slice ht u univ
  simp only [setIntegral_univ,Expansion.mass] at z
  filter_upwards [z] with U e
  change ‖u.w U • (p.kept ht u).rows.full U‖^2 = _
  rw [norm_smul,mul_pow,e,Real.norm_eq_abs,sq_abs]
  ring

theorem edge_normalized (A : Set (Config N)) :
    (p.kept ht u).rows.marginal A / p.spectrum.Q (2*t/p.x) =
      (∫ U in A, u.w U ^ 2 ∂p.edgeLaw (div_pos ht p.hx)) / p.spectrum.Z (2*t/p.x) := by
  rw [Rows.marginal,integral_congr_ae (ae_restrict_of_ae (p.kept_norm ht u)),
    integral_const_mul,HeatSpectrum.Q_eq,p.edge_test]
  exact mul_div_mul_left _ _ (exp_pos _).ne'

end Problem
end KSVacuum.Physical
