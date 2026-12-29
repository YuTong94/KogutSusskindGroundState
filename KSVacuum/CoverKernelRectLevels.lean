import KSVacuum.CoverKernelRectMesh

/-!
# Rectangular periodic response data at every retained level
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas Linearized TreeChart TreeChart.Series
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms

variable {X Y q r l m n j i : ℕ}

namespace RectPlan
variable (a : RectPlan X Y q r l m n j)
variable [NeZero X] [NeZero Y] {c B β : ℝ} (hc : 0 < c) (sf : scale c ≤ B)
  (r₀ : Elliptic.Rate B β) (small : 2*β ≤ jointExponent B)

def microscopic : GridLevel X Y c B β where
  N := X
  M := Y
  T := l*n*m^j
  east_pos := inferInstance
  north_pos := inferInstance
  time_pos := ⟨(Nat.mul_pos (Nat.mul_pos a.l_pos a.n_pos) (pow_pos a.m_pos j)).ne'⟩
  d := 1
  g := identityAxis
  f := identityAxis
  D := Classical.choice (responses (complete_unit hc sf r₀ small) hc)
  family := PeriodicGrid.unit_family hc sf r₀ small

def retained (i : ℕ) : GridLevel X Y c B β :=
  let p := pow_pos a.m_pos (min i j)
  letI : NeZero (m^(min i j)) := ⟨p.ne'⟩
  letI : NeZero (q*m^(j-i)) := ⟨(a.east_pos _).ne'⟩
  letI : NeZero (r*m^(j-i)) := ⟨(a.north_pos _).ne'⟩
  { N := q*m^(j-i)
    M := r*m^(j-i)
    T := l*m^(j-i)
    east_pos := inferInstance
    north_pos := inferInstance
    time_pos := ⟨(a.temporal_pos _).ne'⟩
    d := m^(min i j)*n
    g := (patternOf a.east).axis p
    f := (patternOf a.north).axis p
    D := Classical.choice (responses
      (complete_word (patternOf a.east) (patternOf a.north) p hc sf r₀ small) hc)
    family := PeriodicGrid.pattern_family hc sf r₀ small _ _ p
      (a.east_period i) (a.north_period i) }

def level : ℕ → GridLevel X Y c B β
  | 0 => a.microscopic hc sf r₀ small
  | i+1 => a.retained hc sf r₀ small i

end RectPlan

end KSVacuum.Haar.Forest.Rect.Mesh
