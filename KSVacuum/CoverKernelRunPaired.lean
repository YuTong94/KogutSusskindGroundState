import KSVacuum.CoverKernelRunPair

/-!
# Common exponents for the compact family and the two rounded observations
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas Linearized TreeChart TreeChart.Series
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms

namespace RunPlan
variable {N q l m n j i : ℕ} {hm : 1 < m} {x z b : ℝ}
open Oscillator
variable {c : ℝ} (θ : Threshold) {r : ℕ}
variable {B β τ D α A ρ : ℝ} (hc : 0 < c) (sf : scale c ≤ B)
  (r₀ : Elliptic.Rate B β) (small : 2*β ≤ jointExponent B)

theorem straight_plan (large : 100 ≤ m) (w : 0 < q) (v : 0 < l)
    (eq : 2 ∣ q) (el : 2 ∣ l) :
    RunPlan (q*m^(j+1)) q l m m j := by
  have hm : 0 < m := by omega
  refine ⟨w,v,eq,el,large,le_rfl,Nat.le_self_pow (by decide) _,?_⟩
  rw [pow_succ,← mul_assoc,Nat.mul_div_cancel_left _ (by positivity)]

theorem paired_ranges (hm : 1 < m) (large : 100 ≤ m)
    (ratios : WindowRatios (standardWindows m (by omega)) B β)
    (t : 0 < τ) (D : ℝ) :
    ∃ α A, 0 < α ∧ α ≤ τ ∧ 0 ≤ A ∧
      ∀ ρ, 0 < ρ →
        (∀ δ, 0 < δ → Weak.small (fun b => Families m B β τ D α A ρ b δ)) ∧
        Weak.small (fun x => ∀ {N q : ℕ} [NeZero N] {b : ℝ},
          Weak.GridAt m hm N x b q → (m:ℝ)^2*Weak.R x^2 ≤ N →
            ClockPair θ hc sf r₀ small hm N q x b τ D α A ρ) := by
  obtain ⟨α,A,p,d,k,h⟩ := canonical_ranges ratios r₀ t D
  refine ⟨α,A,p,d,k,?_⟩
  intro ρ pρ
  refine ⟨fun δ u => (h ρ pρ δ u).1,?_⟩
  apply ((h ρ pρ (buffer c) (buffer_pos hc)).2.and (Weak.log_large (9+32*c))).mono
  intro x hx _ v N q _ b g u
  have w := (le_max_right (1:ℝ) _).trans v.2
  exact clock_pair θ hc sf r₀ small g v.1 large hx (by linarith) u (by nlinarith)

end RunPlan

end KSVacuum.Haar.Forest.Rect.Mesh
