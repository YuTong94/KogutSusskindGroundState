import KSVacuum.MicroLocalInitialized
import KSVacuum.CoverKernelFineLarge
import KSVacuum.EllipticPeriodicPulses

/-!
# Common physical parameters for all large block ratios in both scaling regimes
-/

noncomputable section
open Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice

open Physical Uneven.Slab Uneven.Slab.Elliptic
variable {m : ℕ} {c : ℝ}

structure Parameters (m : ℕ) (c : ℝ) where
  large : 100 ≤ m
  time : 0 < c
  β : ℝ
  rate : Elliptic.Rate (scale c) β
  small : 2*β ≤ jointExponent (scale c)
  ratios : WindowRatios (standardWindows m (show 0 < m by omega)) (scale c) β
  τ : ℝ
  P : ℝ
  H : ℝ
  L : ℝ
  α : ℝ
  A : ℝ
  pos : 0 < τ
  active : 0 < α
  le : α ≤ τ
  charge : 0 ≤ A
  plans : ∀ J : ℕ, 200 ≤ J → ∀ ρ, 0 < ρ → ∀ y U, 0 < y → 0 ≤ U →
    Weak.small (fun b => RectPlan.Ready m J (by omega) (scale c) β τ P α A ρ c H L b y U) ∧
    Weak.small (fun x => RectPlan.Ready m J (by omega) (scale c) β τ P α A ρ c H L
      (x/Weak.R x^2) (y*x) (U*x))

theorem Initialized.parameters (u : Initialized c) :
    ∀ᶠ m : ℕ in atTop, Nonempty (Parameters m c) := by
  have hc := u.slab.time
  obtain ⟨β,s,t⟩ := PeriodicGrid.common_rate (scale_pos hc)
  filter_upwards [standard_ratios s,eventually_ge_atTop 100] with m v h
  have p : 0 < m := by omega
  obtain ⟨τ,P,H,L,α,A,a,b,d,e,f⟩ := RectPlan.prepared hc le_rfl s t
    u.slab u.time u.pos u.coeff u.roots p h (v p)
  exact ⟨⟨h,hc,β,s,t,v p,τ,P,H,L,α,A,a,b,d,e,f⟩⟩

theorem physical_parameters :
    ∀ᶠ c in 𝓝[>] (0:ℝ), ∀ᶠ m : ℕ in atTop, Nonempty (Parameters m c) :=
  initialized.mono fun _ h => h.some.parameters

theorem regular_pairs :
    ∀ᶠ c in 𝓝[>] (0:ℝ), ∀ᶠ m : ℕ in atTop,
      ∀ (hm : 1 < m) (θ : Oscillator.Threshold) (d : ℕ) (Z : ℝ),
        ∃ (p : Weak.Constants m θ c) (J : ℝ), d ≤ p.chart.k ∧ Z ≤ p.chart.C ∧
          Microscopic.PairedInput hm p J := by
  filter_upwards [initialized] with c h
  obtain ⟨u⟩ := h
  have hc := u.slab.time
  obtain ⟨β,s,t⟩ := PeriodicGrid.common_rate (scale_pos hc)
  exact Slices.pairs_for_large_ratios hc le_rfl s t u.slab u.time u.pos u.coeff u.roots

end KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
