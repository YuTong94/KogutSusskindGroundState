import KSVacuum.RectNeumannWindow
import KSVacuum.CoverKernelCompactFromWindows

/-!
# Closing the compact part of the pinning path by the physical two-band estimate
-/

noncomputable section
open Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice

open Physical Uneven.Slab Uneven.Slab.Elliptic
variable {m : ℕ} {c x₀ X : ℝ}

namespace Parameters
variable (p : Parameters m c)

theorem local_estimates : p.LocalEstimates := by
  intro k w t
  exact window_bands w p.active p.rate.positive p.rate.pos t p.A

include p in
theorem compact (hm : 1 < m) (hx₀ : 0 < x₀) (X : ℝ) :
    Nonempty (BareCompact hm x₀ X) :=
  LocalEstimates.compact hm p.local_estimates hx₀ X

include p in
theorem compact_gap (hm : 1 < m) (hx₀ : 0 < x₀) (X : ℝ) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ {N : ℕ} (n : Size N) {x u : ℝ}, x ∈ Set.Icc x₀ X →
      u ∈ Set.Icc (0:ℝ) 1 → γ ≤ gap n.pos hm x u / x :=
  LocalEstimates.gap_normalized hm p.local_estimates hx₀ X

end Parameters

/-- A single dyadic blocking ratio may be fixed before specifying any compact interval. -/
theorem dyadic_boxes :
    ∀ᶠ j : ℕ in atTop, 36 ≤ 2^j ∧ ∀ (hm : 1 < 2^j) (x₀ : ℝ), 0 < x₀ →
      ∀ X, Nonempty (BareCompact hm x₀ X) := by
  obtain ⟨c,h⟩ := physical_parameters.exists
  obtain ⟨k,q⟩ := eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop k] with j u
  obtain ⟨p⟩ := q _ (u.trans (Nat.lt_two_pow_self (n := j)).le)
  exact ⟨(show 36 ≤ 100 by decide).trans p.large,fun hm _ => p.compact hm⟩

theorem uniform_pinned (hx₀ : 0 < x₀) (X : ℝ) :
    ∀ᶠ m : ℕ in atTop, ∀ hm : 1 < m, ∃ γ : ℝ, 0 < γ ∧
      ∀ {N : ℕ} (n : Size N) {x u : ℝ}, x ∈ Set.Icc x₀ X →
        u ∈ Set.Icc (0:ℝ) 1 → γ ≤ gap n.pos hm x u / x := by
  obtain ⟨c,h⟩ := physical_parameters.exists
  exact h.mono fun _ v hm => v.some.compact_gap hm hx₀ X

end KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
