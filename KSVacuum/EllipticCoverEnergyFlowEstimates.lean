import KSVacuum.EllipticCoverEnergyFlowWindow

/-!
# Localized magnetic and electric readings on the infinite lattice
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

namespace Flow

open PeriodicGrid Fin.CommRing
variable {r : ℕ} {g f : AxisMap r} {U : Coeff} {B c α R t : ℝ}
  {i₀ : Fin 3} {x y τ u v : ℤ} {a b₀ : Bool}
variable (p : Source k c B α U) (hc : 0 < c) (e : scale c ≤ B)
    (ρ : Rate B α) (s : Level k r R) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (x y u v τ : ℤ)
variable (h : Testable g f)

abbrev Absolute := VectorField Energy.Lattice 1

variable {p₀ : ℝ≥0∞} [Fact (1 ≤ p₀)] [Fact (p₀ < ∞)]

def spatialRead (g f : AxisMap r) (k : ℕ) (c R t : ℝ) (X : VectorField Energy.Lattice p₀) (x y u v τ : ℤ) :=
  (R:ℂ)*scan g f true true x y u v τ (inside axes k c t X 2)

def lineRead (g f : AxisMap r) (k : ℕ) (c t : ℝ) (X : VectorField Energy.Lattice p₀) (a : Fin 3) (x y u v τ : ℤ) :=
  scan g f (decide (a=0)) (decide (a=1)) x y u v τ (inside axes k c t X a)

def temporalRead (g f : AxisMap r) (k : ℕ) (c R t : ℝ) (X : VectorField Energy.Lattice p₀) (a : Fin 3) (x y u v τ : ℤ) :=
  ∫ w in t..t+R, lineRead g f k c w X a x y u v τ

include hc e ρ s ht h

theorem space_decay :
    ‖spatialRead g f k c R t (pack p.abs) x y u v τ‖ ≤
      spacePrice B α * R^2 * loss R * exp (-(α/2/2) * distance k (τ,g.t x+u,f.t y+v)) := by
  obtain ⟨N,H,w⟩ := h x y
  have l := (scan_limit g f true true x y u v τ (inside axes k c t (pack p.abs) 2)).comp H
  refine le_of_tendsto ((tendsto_const_nhds (x := (R:ℂ))).mul l).norm ?_
  filter_upwards [w,H.eventually (eventually_ge_atTop k),
    H.eventually (separation_eq x y u v τ g f k)] with d a b z
  let : NeZero (N d) := ⟨(s.fine.trans_le b).ne'⟩
  rw [← z]
  exact scan_space p hc e ρ s ht x y u v τ a b

theorem line_decay (hi : i₀ ≠ 2) :
    ‖lineRead g f k c t (pack p.abs) i₀ x y u v τ‖ ≤
      timePrice B α * R * exp (-(α/2/2) * distance k (τ,g.t x+u,f.t y+v)) := by
  obtain ⟨N,H,w⟩ := h x y
  have l := (scan_limit g f (decide (i₀=0)) (decide (i₀=1)) x y u v τ
    (inside axes k c t (pack p.abs) i₀)).comp H
  refine le_of_tendsto l.norm ?_
  filter_upwards [w,H.eventually (eventually_ge_atTop k),
    H.eventually (separation_eq x y u v τ g f k)] with d a b z
  let : NeZero (N d) := ⟨(s.fine.trans_le b).ne'⟩
  rw [← z]
  exact scan_time p hc e ρ s ht x y u v τ a b _ _ hi

omit ht in
theorem time_decay (hi : i₀ ≠ 2) (a : 0 ≤ t) (b : t+R ≤ 1) :
    ‖temporalRead g f k c R t (pack p.abs) i₀ x y u v τ‖ ≤
      timePrice B α * R^2 * exp (-(α/2/2) * distance k (τ,g.t x+u,f.t y+v)) := by
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := timePrice B α * R * exp (-(α/2/2) * distance k (τ,g.t x+u,f.t y+v)))
    (f := fun w => lineRead g f k c w (pack p.abs) i₀ x y u v τ) ?_).trans_eq ?_
  · intro w hw
    rw [Set.uIoc_of_le (le_add_of_nonneg_right s.radius.le)] at hw
    exact line_decay p hc e ρ s ⟨a.trans hw.1.le,hw.2.trans b⟩ x y u v τ h hi
  rw [add_sub_cancel_left,abs_of_pos s.radius]
  ring

end Flow

end Energy

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
