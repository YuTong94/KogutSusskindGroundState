import KSVacuum.CoverKernelRectLevels
import KSVacuum.RootedJetGridSteps

/-!
# Physical response transitions on the rectangular run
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

private theorem replaceWidth {k U V T u v t d b b' : ℕ}
    [NeZero U] [NeZero V] [NeZero u] [NeZero v]
    {P : Mesh k U V T u v t} {g f : AxisMap d} (x y : Pattern n)
    (p : 0 < b) (p' : 0 < b') (e : b' = b)
    (h : P.GridStep g f (x.axis p) (y.axis p) X Y c B β) :
    P.GridStep g f (x.axis p') (y.axis p') X Y c B β := by
  subst b'
  exact h

def startMove :
    GridMove (a.microscopic hc sf r₀ small) (a.retained hc sf r₀ small 0) where
  k := n
  w := window a.n_pos
  P := a.initialMesh
  step := by
    let : NeZero (q*m^j) := ⟨(a.east_pos j).ne'⟩
    let : NeZero (r*m^j) := ⟨(a.north_pos j).ne'⟩
    exact replaceWidth (patternOf a.east) (patternOf a.north)
      one_pos (pow_pos a.m_pos (min 0 j)) (by simp)
      (a.initialMesh.first_grid hc sf r₀ small a.east_ordinary a.north_ordinary
        a.initial_time (by ring))
  time := fun _ _ => rfl

def laterMove (h : i < j) :
    GridMove (a.retained hc sf r₀ small i) (a.retained hc sf r₀ small (i+1)) where
  k := m
  w := window a.m_pos
  P := a.laterMesh h
  step := by
    let : NeZero (q*m^(j-i)) := ⟨(a.east_pos _).ne'⟩
    let : NeZero (r*m^(j-i)) := ⟨(a.north_pos _).ne'⟩
    let : NeZero (q*m^(j-(i+1))) := ⟨(a.east_pos _).ne'⟩
    let : NeZero (r*m^(j-(i+1))) := ⟨(a.north_pos _).ne'⟩
    let : NeZero (m^(min i j)) := ⟨(pow_pos a.m_pos _).ne'⟩
    have p := pow_pos a.m_pos (min i j)
    have u := Nat.mul_pos a.m_pos p
    have e : m^(min (i+1) j) = m * m^(min i j) := by
      rw [min_eq_left h,min_eq_left h.le,pow_succ']
    exact replaceWidth (patternOf a.east) (patternOf a.north) u (pow_pos a.m_pos _) e
      ((a.laterMesh h).next_grid hc sf r₀ small _ _ p (a.east_period i) (a.north_period i)
        (fun _ _ => rfl) (fun _ _ => rfl) (a.later_time h) (RunPlan.factor m h l)
        (a.later_east h) (a.later_north h) u)
  time := fun _ _ => rfl

end RectPlan

end KSVacuum.Haar.Forest.Rect.Mesh
