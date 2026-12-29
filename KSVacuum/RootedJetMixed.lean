import KSVacuum.RootedJetExchange
import KSVacuum.RootedJetPolarization

/-!
# The mixed derivative of an absolutely summable series at its first possible degree
-/

noncomputable section
open Filter Topology Metric Finset
open scoped ContDiff Classical Quaternion
namespace KSVacuum.Haar.Forest.Rect.Jets

open Atlas TreeChart TreeChart.Series Perturbed.Variance.Roots
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {N M T d r : ℕ} {α C : ℝ} {P : Coefficient d}
  {u : E} {W : E → Edge N M T → GroupQ}
  (h : ∀ n, ∃ D, ∀ e, Link n (fun t => W t e) D)
  (v : Energy.Lattice) (s : Controlled P α C) (p : 0 < α) (z : W u = 1)

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NeZero N] [NeZero M] [NeZero T]
  {Y : F → E} (w : ∀ i, FamilyAt (Y 0) (fun t => W t i)) (b : ContDiffAt ℝ ∞ Y 0)
  (one : W (Y 0) = 1) (V : Fin d → F)

def slotRate (W : E → Edge N M T → GroupQ) (Y : F → E) (v : Energy.Lattice)
    (s : Slot) :=
  fderiv ℝ (fun t => Series.component v (W (Y t)) s) 0

include w b one

theorem mixed_monomial (I : Slots d) :
    iteratedFDeriv ℝ d (fun t => monomial v (W (Y t)) I) 0 V =
      ∑ σ : Equiv.Perm (Fin d), ∏ i, slotRate W Y v (I i) (V (σ i)) :=
  FlatJet.product_mixed (u := fun i t => Series.component v (W (Y t)) (I i))
    (fun i => flat_component v w b (I i) one) V

theorem mixed_contribution (P : Coefficient d) (I : Slots d) :
    iteratedFDeriv ℝ d (fun t => contribution P v (W (Y t)) I) 0 V =
      P v I * ∑ σ : Equiv.Perm (Fin d), ∏ i, slotRate W Y v (I i) (V (σ i)) := by
  have m := FlatJet.product (u := fun i t => Series.component v (W (Y t)) (I i))
    (s := univ) (fun i _ => flat_component v w b (I i) one)
  have h : ContDiffAt ℝ d (fun t => monomial v (W (Y t)) I) 0 := m.smooth.of_le (by simp)
  change iteratedFDeriv ℝ d (fun t => P v I • monomial v (W (Y t)) I) 0 V = _
  rw [iteratedFDeriv_const_smul_apply' h,_root_.smul_apply,smul_eq_mul,
    mixed_monomial v w b one V]

include s p in
theorem leading_family :
    HasSum (fun I => P v I *
      ∑ σ : Equiv.Perm (Fin d), ∏ i, slotRate W Y v (I i) (V (σ i)))
      (iteratedFDeriv ℝ d (fun t => evaluate P v (W (Y t))) 0 V) :=
  (mixed_family v s p w b V).congr_fun fun I => (mixed_contribution v w b one V P I).symm

end KSVacuum.Haar.Forest.Rect.Jets
