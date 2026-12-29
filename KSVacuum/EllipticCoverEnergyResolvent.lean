import KSVacuum.EllipticCoverEnergyWalk

/-!
# Convergence in operator norm of the massive walk and its recursion
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open MeasureTheory Filter LinearMap
open scoped InnerProductSpace ComplexConjugate Topology
variable {n b d k N m L : ℕ} {i j : ℤ}
namespace Exhaustion

open scoped ENNReal
namespace Energy

variable {G H : Type} [AddCommGroup G] [AddCommGroup H]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (p < ∞)]
  {a c : ℝ} {u v : Signal G p} {e : Frame G}

def walkTerm (e : Frame G) (k : ℕ) (a : ℝ) (n : ℕ) : Op G p :=
  (Walk.weight k a n : ℂ) • hops e n

def invMass (e : Frame G) (k : ℕ) (a : ℝ) : Op G p := ∑' n, walkTerm e k a n

theorem walkTerm_le (e : Frame G) (k : ℕ) (a : ℝ) (n : ℕ) :
    ‖(walkTerm e k a n : Op G p)‖ ≤ Walk.weight k a n := by
  rw [walkTerm,norm_smul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Walk.weight_nonneg ..)]
  exact mul_le_of_le_one_right (Walk.weight_nonneg ..) (hop_power e n)

theorem walk_series (e : Frame G) (k : ℕ) (ha : 0 < a) :
    HasSum (walkTerm e k a) (invMass e k a : Op G p) :=
  (Summable.of_norm_bounded (Walk.weight_sum k ha).summable (walkTerm_le e k a)).hasSum

theorem invMass_le (e : Frame G) (k : ℕ) (ha : 0 < a) :
    ‖(invMass e k a : Op G p)‖ ≤ 1/a^2 := by
  have h := Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (walkTerm_le (p := p) e k a) (Walk.weight_sum k ha).summable
  exact (norm_tsum_le_tsum_norm h).trans ((h.tsum_le_tsum
    (walkTerm_le e k a) (Walk.weight_sum k ha).summable).trans_eq (Walk.weight_sum k ha).tsum_eq)

omit [AddCommGroup G] [Fact (p < ∞)] in
theorem series_action {f : ℕ → Op G p} {A : Op G p} (h : HasSum f A) (u : Signal G p) :
    HasSum (fun n => f n u) (A u) :=
  (ContinuousLinearMap.apply ℂ (Signal G p) u).hasSum h

theorem invMass_sum (e : Frame G) (k : ℕ) (ha : 0 < a) (u : Signal G p) :
    HasSum (fun n => (Walk.weight k a n : ℂ) • hops e n u) (invMass e k a u) :=
  (series_action (walk_series e k ha) u).congr_fun (fun _ => rfl)

theorem recursion (e : Frame G) (k : ℕ) (ha : 0 < a) (u : Signal G p) :
    invMass e k a u = ((Walk.denom k a:ℂ)⁻¹) • u +
      (Walk.ratio k a:ℂ) • hop e (invMass e k a u) := by
  have h := invMass_sum e k ha u
  have w := ((hop e).hasSum h).const_smul (Walk.ratio k a:ℂ)
  have v := h.summable.sum_add_tsum_nat_add 1
  conv_lhs => rw [← h.tsum_eq,← v,sum_range_one]
  rw [← w.tsum_eq]
  congr 1
  · simp [Walk.weight,hops_zero]
  apply tsum_congr
  intro n
  rw [map_smul,smul_smul,hops_succ]
  congr 1
  simp only [Walk.weight,pow_succ,Complex.ofReal_mul]
  ring

end Energy

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
