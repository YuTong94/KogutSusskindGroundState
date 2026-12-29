import KSVacuum.MicroHeatDyadic
import KSVacuum.PWHeatTable

/-!
# Exact electric spectral action of the unrestricted lattice heat density
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

open Tensor

theorem damping_product {N n : ℕ} (t : ℝ) (i : Multi N n) :
    ∏ e, damping t (i e).1.val = exp (-t * (PW.energy i/2)) := by
  simp only [PW.energy,profile,sum_div,mul_sum,exp_sum,damping]

theorem free_action {N n : ℕ} {t : ℝ} (ht : 0 < t) (i : Multi N n) (U : Config N) :
    (∫ V, (freeDensity t U V : ℂ) * Tensor.psi i V ∂law N) =
      (exp (-t * (PW.energy i/2)):ℂ) * Tensor.psi i U := by
  let f := fun (e : Edge N) (z : GroupQ) => (oneLink t (U e) z:ℂ) * phi (i e) z
  have h (e : Edge N) : (∫ z, f e z ∂probability) =
      (damping t (i e).1.val:ℂ) * phi (i e) (U e) :=
    oneLink_action ht (U e) (i e).2.1 (i e).2.2
  have e : (∫ V, (freeDensity t U V : ℂ) * Tensor.psi i V ∂law N) =
      ∫ V, ∏ j, f j (V j) ∂law N := by
    apply integral_congr_ae
    filter_upwards with V
    rw [freeDensity,Complex.ofReal_prod,psi_apply,← prod_mul_distrib]
  rw [e,integral_fintype_prod_eq_prod (E := fun _ : Edge N => GroupQ) f]
  simp only [h,prod_mul_distrib,← Complex.ofReal_prod,damping_product,psi_apply]

end KSVacuum.Physical.PW.Micro
