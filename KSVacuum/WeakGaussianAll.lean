import KSVacuum.PhysicalGaussianEndpoint
import KSVacuum.WeakGaussianFloor

/-!
# Uniform path gaps for every sufficiently large integer pin ratio
-/

noncomputable section
open Real Filter Topology
namespace KSVacuum.Physical

open Haar.Forest.Rect.Slices Haar.Forest.Rect.Mesh.MicroSlice
open TheoremOne

/-- Proposition on the weak-box gap, at full pinning and independently
of the even side count. The threshold may depend on the pitch. -/
theorem eventual_weak_box : ∀ᶠ m : ℕ in atTop, 36 ≤ m ∧ ∀ hm : 1 < m, WeakBox hm :=
  weak_box_of_layers gaussian_layers

theorem dyadic_weak_box :
    ∀ᶠ j : ℕ in atTop, 36 ≤ 2^j ∧ ∀ hm : 1 < 2^j, WeakBox hm :=
  dyadic_weak_box_of_layers gaussian_layers

/-- The gap argument only needs the geometric and analytic estimates
for sufficiently large pitches, all of which hold for integer pitches. -/
theorem eventual_gap :
    ∀ᶠ m : ℕ in atTop, 36 ≤ m ∧ ∀ h : 1 < m, GapConclusion h ∧ CommonGap h := by
  obtain ⟨r,u⟩ := MicroEuler.short_eventually.exists
  have t : ∀ᶠ c in 𝓝[>] (0:ℝ), c < r ∧ c < 1/2 := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds u.pos),
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with c a b
    exact ⟨a,b⟩
  obtain ⟨c,h,s,e⟩ := (physical_parameters.and t).exists
  have hs : 2*c ≤ 1 := by linarith only [e]
  filter_upwards [h] with m q
  obtain ⟨v⟩ := q
  exact ⟨(by decide : 36 ≤ 100).trans v.large,
    fun hm => (gaussian_layers forty (hm:=hm) hs u s v).fixed_ratio hs⟩

/-- An explicit threshold on the side count is unnecessary. One small
coupling interval works simultaneously for all even counts. -/
theorem eventual_floor :
    ∀ᶠ m : ℕ in atTop, 36 ≤ m ∧ ∀ hm : 1 < m,
      ∃ x₀ : ℝ, 0 < x₀ ∧ x₀ < 1 ∧ 1/60 < log 2 / 41 ∧
        ∀ x ∈ Set.Ioc (0:ℝ) x₀, log 2 / 41 ≤ sInf (pinned hm x) ∧
          ∀ (N : ℕ) [NeZero N], 4 ≤ N → Even N →
            log 2 / 41 ≤ FixedBox.E₁ hm N x 1 - FixedBox.E₀ hm N x 1 :=
  eventual_weak_box

end KSVacuum.Physical
