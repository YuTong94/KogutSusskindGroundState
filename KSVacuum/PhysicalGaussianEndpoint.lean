import KSVacuum.CoverKernelLayerActual
import KSVacuum.WeakMaxwellEventual
import KSVacuum.WeakMaxwellDyadic

/-!
# The weak endpoint and both fixed-box gap bounds for a common dyadic pin
-/

noncomputable section
open Filter Topology
namespace KSVacuum.Physical

open Haar.Forest.Rect.Slices Haar.Forest.Rect.Mesh.RunPlan Haar.Forest.Rect.Mesh.MicroSlice

variable {m : ℕ} {hm : 1 < m} {c J : ℝ} {θ : Oscillator.Threshold}

open Uneven.Slab

/-- The constants are fixed before x, N, the split and the schedules.
The physical reductions use the same numbered kernels on both circles. -/
theorem gaussian_layers (θ : Oscillator.Threshold) {m : ℕ} {c r : ℝ}
    {hm : 1 < m} (hs : 2*c ≤ 1) (q : MicroEuler.Short r) (d : c < r)
    (v : Parameters m c) : GaussianLayers hm v θ := by
  refine ⟨symbolRate v.β,symbolPrice m (scale c) v.β,symbolGap m (scale c),
    symbolTop m (scale c) v.β,?_⟩
  apply (FreeStep.eventual_sizes v θ hs).mono
  intro x _ _ u hx N _ _ _ g j a b
  exact ⟨a.actual_pair v hx (u a rfl) b q d⟩

/-- Both gap bounds hold for one dyadic blocking ratio chosen before X.
All sufficiently large exponents work. -/
theorem dyadic_gap :
    ∀ᶠ j : ℕ in atTop, 36 ≤ 2^j ∧ ∀ h : 1 < 2^j, GapConclusion h ∧ CommonGap h :=
  dyadic_gap_of_layers gaussian_layers

theorem fixed_gap (j₀ : ℕ) :
    ∃ j : ℕ, j₀ ≤ j ∧ 36 ≤ 2^j ∧ ∃ h : 1 < 2^j, GapConclusion h ∧ CommonGap h :=
  fixed_gap_of_layers gaussian_layers j₀

end KSVacuum.Physical
