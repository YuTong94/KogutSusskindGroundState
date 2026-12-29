import KSVacuum.CoverKernelSemigroupStrong
import KSVacuum.CoverKernelSemigroupPair
import KSVacuum.MicroHeatElectric
import KSVacuum.PWHeatLimit

/-!
# The free electric evolution acts diagonally on Haar L²
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro.Evolution
open Haar Tensor

variable {N m n : ℕ} (hn : 0 < N) {u v w : Hilbert N}
variable {t : ℝ} (ht : 0 < t)

def electric {N : ℕ} : Hilbert N →ₗ[ℂ] Hilbert N := operator (free_continuous ht)

theorem electric_coeff (i : Multi N n) (v : Hilbert N) :
    coeff i (electric ht v) = (exp (-t * (PW.energy i/2)):ℂ) * coeff i v := by
  have s (U V : Config N) : freeDensity t U V = freeDensity t V U :=
    prod_congr rfl fun _ _ => oneLink_symmetric t _ _
  unfold coeff mode electric
  rw [symmetric_pair _ _ s,wave_pair,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with V
  rw [free_action ht,map_mul,Complex.conj_ofReal,mul_assoc]

theorem electric_compared (v : Hilbert N) : Compared (electric ht v) v := by
  intro n i
  rw [electric_coeff]
  have p := exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le) (half_energy_nonneg i))
  simpa only [Complex.ofReal_one,one_mul] using compare_scalar (exp_pos _).le p (coeff i v)

include hn in
theorem electric_norm (v : Hilbert N) : ‖electric ht v‖ ≤ ‖v‖ :=
  (electric_compared ht v).norm hn

end KSVacuum.Physical.PW.Micro.Evolution
