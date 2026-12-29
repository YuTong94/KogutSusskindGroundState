import KSVacuum.CoverKernelRectPlan

/-!
# A rectangular sequence with straight later moves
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
open RunPlan
variable (a : RectPlan X Y q r l m n j)

def initialMesh : Mesh n X Y (l*n*m^j) (q*m^j) (r*m^j) (l*m^j) :=
  ⟨a.east,a.north,straight (a.temporal_pos j) (dvd_mul_of_dvd_left a.temporal _)
    (a.large.trans a.lower) (by ring)⟩

def laterMesh (h : i < j) :
    Mesh m (q*m^(j-i)) (r*m^(j-i)) (l*m^(j-i))
      (q*m^(j-(i+1))) (r*m^(j-(i+1))) (l*m^(j-(i+1))) :=
  ⟨straight (a.east_pos _) (dvd_mul_of_dvd_left a.east_even _) a.large (factor m h q),
    straight (a.north_pos _) (dvd_mul_of_dvd_left a.north_even _) a.large (factor m h r),
    straight (a.temporal_pos _) (dvd_mul_of_dvd_left a.temporal _) a.large (factor m h l)⟩

theorem initial_time (t : ℤ) : a.initialMesh.time.axis.t t = t*n :=
  straight_axis (X := l*n*m^j) (a.temporal_pos j) (dvd_mul_of_dvd_left a.temporal _)
    (a.large.trans a.lower) (by ring) t

theorem later_east (h : i < j) (t : ℤ) : (a.laterMesh h).east.axis.t t = t*m :=
  straight_axis (a.east_pos _) (dvd_mul_of_dvd_left a.east_even _) a.large (factor m h q) t

theorem later_north (h : i < j) (t : ℤ) : (a.laterMesh h).north.axis.t t = t*m :=
  straight_axis (a.north_pos _) (dvd_mul_of_dvd_left a.north_even _) a.large (factor m h r) t

theorem later_time (h : i < j) (t : ℤ) : (a.laterMesh h).time.axis.t t = t*m :=
  straight_axis (a.temporal_pos _) (dvd_mul_of_dvd_left a.temporal _) a.large (factor m h l) t

theorem east_period (i : ℕ) (t : ℤ) :
    (patternOf a.east).p (t+(↑(m^(min i j)):ℤ)*(q*m^(j-i) : ℕ)) =
      (patternOf a.east).p t + X := by
  rw [← Nat.cast_mul,spread]
  exact a.east.periodic.knot t

theorem north_period (i : ℕ) (t : ℤ) :
    (patternOf a.north).p (t+(↑(m^(min i j)):ℤ)*(r*m^(j-i) : ℕ)) =
      (patternOf a.north).p t + Y := by
  rw [← Nat.cast_mul,spread]
  exact a.north.periodic.knot t

end RectPlan

end KSVacuum.Haar.Forest.Rect.Mesh
