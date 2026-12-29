import KSVacuum.RegularUpperCompactMass
import KSVacuum.CoverKernelCompactClock
import KSVacuum.PinnedTraces

/-!
# Regular mass on each physical circle and the reference-law normalization
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open RunPlan
variable {m N l q n j : ℕ} {c x x₀ X y z b u v t : ℝ}

open Atlas Linearized TreeChart TreeChart.Series
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms
namespace FixedStop
open MicroSlice.Tile
variable {a : FixedStop m N x y} {k r : ℕ} (s : a.Clock k c t)
  (h : Zone x₀ c y) (l₀ : x₀ ≤ x) (l₁ : x ≤ X)
  (p : 2 ≤ r) (u' : r ≤ 4)

open Uneven.Slab Uneven.Slab.Elliptic
open scoped ENNReal
variable [NeZero N] {B β : ℝ} (sf : scale c ≤ B) (r₀ : Elliptic.Rate B β)
  (small : 2*β ≤ jointExponent B)
local notation "P₀" => s.plan (lt_of_lt_of_le (by decide : 0 < 2) p)
local notation "T₀" => RunPlan.run P₀ h.time sf r₀ small
local notation "z₀" => spacing m (firstPitch m N) (x/N)

variable {R : ℕ} {τ D α A ρ H L : ℝ}
  (ready : RectPlan.Ready m R a.m_pos B β τ D α A ρ c H L
    y (floorLength x₀ c) (ceilLength X c))
  (ha : 0 < α) (gap : 200 ≤ R) (hρ : 0 < ρ)
local notation "κ₀" => manyRate (standardWindows m a.m_pos) R ρ c B / 2 / 2
local notation "ν₀" => GridLevel.law (GridRun.level T₀ 0)
  (GridLevel.kernelDensity (GridRun.level T₀ 0) (x/N))

variable {G : Entries} {S : ℝ}
  (start : Initial (((s.plan (zero_lt_two.trans_le p)).run h.time sf r₀ small).level 0)
    (x/N) τ D ρ H S G)

local notation "E₀" => logPrice m y (ceilLength X c)
  (pressureBudget (standardWindows m a.m_pos) α A B β ρ H)
local notation "ℒ₀" => faceLossPrice κ₀ * ceilLength X c ^ 3 * y
local notation "Z₀" => GridLevel.kernelMass (GridRun.level T₀ 0) (x/N)

open Physical
variable (half : faceLossPrice (manyRate (standardWindows m a.m_pos) R ρ c B / 2 / 2) *
    ceilLength X c ^ 3 * y ≤ 1/2) (hN : 2 ≤ N) (hm : 1 < m)
local notation "L₀" => Projection.fineLaw hN hm (h.start.trans_le l₀) (le_refl 0)
  (Slices.micro_pos (N := N) h.time) r s.inside
local notation "C₀" => GridRun.leadingScalar T₀ α A G z₀
  (S * GridLevel.sites (GridRun.level T₀ 0))

theorem regular_of_first {Z S E B : ℝ} (h : Transfer.FirstScale Z S E B 0) :
    Problem.RegularMass Z S E B := by
  obtain ⟨total,W,w,f,u,v⟩ := h.mass
  have e : Z = total := v.2.antisymm (by simpa only [neg_zero,exp_zero,one_mul] using v.1)
  exact ⟨W,w,e.symm ▸ f,e.symm ▸ u⟩

theorem exp_interval {Z S F : ℝ} (h : 0 < Z) (e : |log Z-S| ≤ F) :
    Z ∈ Set.Icc (exp (S-F)) (exp (S+F)) := by
  obtain ⟨u,v⟩ := abs_le.mp e
  constructor
  · exact (exp_le_exp.mpr (show S-F ≤ log Z by linarith)).trans_eq (exp_log h)
  exact (exp_log h).symm.trans_le (exp_le_exp.mpr (by linarith))

include l₀ l₁ u' ready ha gap hρ start half

theorem Clock.regular_mass :
    Problem.RegularMass
      ((physicalProblem hN hm (h.start.trans_le l₀) (le_refl 0)).spectrum.Z (r*t/x))
      (r*t*(a.rate sf r₀ small h.time α A G S)) E₀ (log 2) := by
  rw [← s.spectral h l₀ p sf r₀ small hN hm start.bound]
  exact regular_of_first (s.firstScale h l₀ l₁ p u' sf r₀ small ready ha gap hρ start half)

theorem Clock.mass_interval :
    (L₀).real Set.univ ∈ Set.Icc (exp (C₀-E₀)) (exp (C₀+E₀)) := by
  have f := Projection.fine_mass hN hm (h.start.trans_le l₀) (le_refl 0)
    (Slices.micro_pos (N := N) h.time) p s.inside
  rw [s.duration (h.start.trans_le l₀),← mul_div_assoc] at f
  have d := s.canonical h l₀ l₁ p u' sf r₀ small ready ha start
  rw [f,← s.spectral h l₀ p sf r₀ small hN hm start.bound,s.linear h p sf r₀ small d S]
  exact exp_interval (((T₀).level 0).kernelMass_pos start.pos h.time start.bound)
    (s.log_mass h l₀ l₁ p u' sf r₀ small ready ha gap hρ start half)

end FixedStop

end KSVacuum.Haar.Forest.Rect.Mesh
