import KSVacuum.RegularUpperCompactLengths
import KSVacuum.RegularUpperPressureKernel
import KSVacuum.CoverKernelRectReady

/-!
# A single microscopic list for both compact clocks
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

structure Initial [NeZero N] {B β : ℝ} (U : GridLevel N N c B β)
    (z τ D ρ H S : ℝ) (G : Entries) : Prop where
  pos : 0 < z
  bound : 36*(z*c) ≤ 1
  nonneg : 0 ≤ H
  invariant : U.Invariant G
  admissible : Series.Admissible G τ D
  expansion : U.InitialEstimate ρ z G (S * U.sites) H (U.kernelDensity z)

end FixedStop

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

include l₀ l₁ ready

theorem Clock.initial :
    ∃ (G : Entries) (S : ℝ), ∀ (r : ℕ) (p : 2 ≤ r), r ≤ 4 →
      Initial (((s.plan (lt_of_lt_of_le (by decide : 0 < 2) p)).run
        h.time sf r₀ small).level 0) (x/N) τ D ρ H S G := by
  have hx := h.start.trans_le l₀
  have hz := div_pos hx (Nat.cast_pos.mpr a.N_pos)
  have seed := ready.seed (x/N) hz (a.first hx)
  obtain ⟨G,S,g,f⟩ := seed.start
  refine ⟨G,S,?_⟩
  intro r p u'
  have d := s.plan (lt_of_lt_of_le (by decide : 0 < 2) p)
  have : NeZero (r*k*firstPitch m N*m^a.j) :=
    ⟨(Nat.mul_pos (Nat.mul_pos d.l_pos d.n_pos) (pow_pos a.m_pos _)).ne'⟩
  obtain ⟨ax,at₀⟩ := s.bands h l₀ l₁ p u'
  have g₀ := floor_pos h.start h.time
  have w : 2*floorLength x₀ c ≤ N*(x/N) := by linarith only [ax.1,a.cut.pos,g₀]
  obtain ⟨inv,start,_⟩ := f N N (r*k*firstPitch m N*m^a.j) h.time sf r₀ small w w
    (by linarith only [at₀.1,a.cut.pos,g₀])
  exact ⟨hz,seed.bound,seed.nonneg,inv,g,start⟩

end FixedStop

end KSVacuum.Haar.Forest.Rect.Mesh
