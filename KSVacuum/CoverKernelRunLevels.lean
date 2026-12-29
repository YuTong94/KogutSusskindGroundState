import KSVacuum.CoverKernelRunMesh

/-!
# Microscopic and retained response grids in the blocking plan
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas Linearized TreeChart TreeChart.Series
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms
variable {N q l m n j i : ℕ}

namespace RunPlan
variable (a : RunPlan N q l m n j)
variable [NeZero N] {c B β : ℝ} (hc : 0 < c) (sf : scale c ≤ B)
  (r₀ : Elliptic.Rate B β) (small : 2*β ≤ jointExponent B)

def microscopic : GridLevel N N c B β where
  N := N
  M := N
  T := l*n*m^j
  east_pos := inferInstance
  north_pos := inferInstance
  time_pos := ⟨(Nat.mul_pos (Nat.mul_pos a.l_pos a.n_pos) (pow_pos a.m_pos j)).ne'⟩
  d := 1
  g := identityAxis
  f := identityAxis
  D := Classical.choice (responses (complete_unit hc sf r₀ small) hc)
  family := PeriodicGrid.unit_family hc sf r₀ small

/-- The original word is retained at every later level. The microscopic
width attached to a coarse step is multiplied by the number of first
blocks in the coarse block. After the last move the level stays constant. -/
def retained (i : ℕ) : GridLevel N N c B β :=
  let p := pow_pos a.m_pos (min i j)
  letI : NeZero (m^(min i j)) := ⟨p.ne'⟩
  letI : NeZero (q*m^(j-i)) := ⟨(a.spatial_pos _).ne'⟩
  { N := q*m^(j-i)
    M := q*m^(j-i)
    T := l*m^(j-i)
    east_pos := inferInstance
    north_pos := inferInstance
    time_pos := ⟨(a.temporal_pos _).ne'⟩
    d := m^(min i j)*n
    g := a.word.axis p
    f := a.word.axis p
    D := Classical.choice (responses (complete_word a.word a.word p hc sf r₀ small) hc)
    family := PeriodicGrid.pattern_family hc sf r₀ small a.word a.word p (a.period i) (a.period i) }

def level : ℕ → GridLevel N N c B β
  | 0 => a.microscopic hc sf r₀ small
  | i+1 => a.retained hc sf r₀ small i

end RunPlan

end KSVacuum.Haar.Forest.Rect.Mesh
