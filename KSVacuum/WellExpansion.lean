import KSVacuum.Oscillator
import KSVacuum.LemmaTwo
import Mathlib.Tactic.Module

/-!
# Expansion of the full pinned classical potential in §7.1

The linearization of a face uses the same angular convention as the
periods. The estimates are uniform in the number of sites, with explicit
polynomial losses, and hold before any gauge fixing.
-/

noncomputable section
open scoped Quaternion
namespace KSVacuum
open Axis Hodge

theorem plaquette_approx {U A : Links} {ε : ℝ} (h : LinkApprox U A ε) (v : Site) :
    Approx (plaquette U v) (curl A v) (4*ε) := by
  have e := ((h v x).mul (h (move v x 1) y)).mul
    ((h v y).mul (h (move v y 1) x)).reverse
  have k : curl A v = A v x + A (move v x 1) y + -(A v y + A (move v y 1) x) := by
    unfold curl fwd component
    abel
  rw [k, show 4*ε = ε+ε+(ε+ε) by ring]
  exact e

theorem plaquette_cubic {A : Links} (h : Angular A) {ε : ℝ} (he : ∀ v i, ‖A v i‖ ≤ ε)
    (v : Site) :
    |‖plaquette (expLinks A 1) v - 1‖^2 - 1/4*‖curl A v‖^2| ≤ 24*ε^3 := by
  have e := (plaquette_approx (angular_linkApprox h he) v).squared_error
  have k : curl ((1/2:ℝ) • A) v = (1/2:ℝ) • curl A v := by
    simp only [curl, fwd, component, Pi.smul_apply, smul_sub]
  rw [k, norm_smul_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)] at e
  ring_nf at e ⊢
  exact e

theorem magnetic_cubic (N : ℕ) {A : Links} (h : Angular A) {ε : ℝ}
    (he : ∀ v i, ‖A v i‖ ≤ ε) :
    |magnetic N (expLinks A 1) - 1/4 * mass N (curl A)| ≤ 24 * (N:ℝ)^2 * ε^3 := by
  rw [magnetic_eq N (expLinks_unitary h _), mass, siteSum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply (Finset.sum_le_card_nsmul _ _ (24*ε^3) (fun v _ => plaquette_cubic h he (liftSite v))).trans
  simp only [Sites, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_mul]
  exact le_of_eq (by ring)

theorem Plan.potential_cubic {N M : ℕ} (r : Plan N M) (p : Profile)
    {A : Links} (h : Angular A) {ε : ℝ} (he : ∀ v i, ‖A v i‖ ≤ ε) :
    |r.potential p 1 (expLinks A 1) - 1/2 * stiffness r 1 A| ≤
      48 * (N:ℝ)^4 * ε^3 + 12 * (15^r.depth * N * (ε/2))^3 := by
  have hm := mul_le_mul_of_nonneg_left (magnetic_cubic N h he)
    (by positivity : 0 ≤ 2*(N:ℝ)^2)
  rw [← abs_of_nonneg (by positivity : 0 ≤ 2*(N:ℝ)^2), ← abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ 2*(N:ℝ)^2)] at hm
  have hp := r.pin_cubic p h he
  unfold potential stiffness pinMass
  rw [abs_le]
  have k := abs_le.mp hm
  have j := abs_le.mp hp
  constructor <;> linarith

theorem potential_cubic_large_ratio (m : ℕ) (hm : 1 < m) (hm' : 15 ≤ m)
    {N : ℕ} (hn : 0 < N) (p : Profile) {A : Links} (h : Angular A)
    {ε : ℝ} (he : ∀ v i, ‖A v i‖ ≤ ε) :
    let r := (Plan.manuscript m hm N).2
    |r.potential p 1 (expLinks A 1) - 1/2 * stiffness r 1 A| ≤
      50 * (N:ℝ)^6 * ε^3 := by
  let r := (Plan.manuscript m hm N).2
  have hp : (15 : ℝ)^r.depth ≤ N := by exact_mod_cast Plan.large_ratio_growth m hm hm' N hn
  have hε := (norm_nonneg _).trans (he 0 .x)
  have hN : (1:ℝ) ≤ N := by exact_mod_cast hn
  apply (r.potential_cubic p h he).trans
  calc
    _ ≤ 48 * (N:ℝ)^6 * ε^3 + 12 * (N * (N:ℝ) * (ε/2))^3 := by gcongr; norm_num
    _ ≤ _ := by nlinarith [show 0 ≤ (N:ℝ)^6*ε^3 by positivity]

/-- An explicit lower bound inside an inverse-polynomial neighbourhood
of the origin in transverse angular coordinates. -/
theorem inner_well (m : ℕ) (hm : 1 < m) (hm' : 15 ≤ m)
    {N : ℕ} (hn : 0 < N) (p : Profile) {A : Links} (h : Angular A)
    (ha : Periodic N A) (ho : Orthogonal N A) {ε : ℝ} (he : ∀ v i, ‖A v i‖ ≤ ε)
    (hb : ε^2 ≤ totalMass N A) (hs : 300 * (N:ℝ)^6 * ε ≤ 1) :
    1/4 * totalMass N A ≤ (Plan.manuscript m hm N).2.potential p 1 (expLinks A 1) := by
  have h1 := coercive (Plan.manuscript m hm N).2 hn ha ho zero_le_one le_rfl
  have h2 := (abs_le.mp (potential_cubic_large_ratio m hm hm' hn p h he)).1
  have h3 := mul_le_mul_of_nonneg_right hs (sq_nonneg ε)
  linarith

end KSVacuum
