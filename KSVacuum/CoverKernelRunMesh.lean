import KSVacuum.CoverKernelRunPlan

/-!
# Unequal first mesh and straight later meshes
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

variable {k X x : ℕ}

theorem clock (p : 0 < x) (r : 100 ≤ k) (e : X = x*k) : KSVacuum.Grid X x :=
  ⟨p,by rw [e]; exact Nat.le_mul_of_pos_right _ (by omega)⟩

theorem has_pitch (p : 0 < x) (r : 100 ≤ k) (e : X = x*k) :
    (clock p r e).pitch = k := by rw [Grid.pitch,e,Nat.mul_div_cancel_left _ p]

/-- The straight rule at count `x`, with no change of endpoint convention. -/
def straight (p : 0 < x) (v : 2 ∣ x) (r : 100 ≤ k) (e : X = x*k) :
    Partition k X x := ofGrid (clock p r e) (has_pitch p r e) v r

theorem straight_axis (p : 0 < x) (v : 2 ∣ x) (r : 100 ≤ k) (e : X = x*k)
    (i : ℤ) : (straight p v r e).axis.t i = i*k :=
  (clock p r e).uniform e i

theorem straight_ordinary (p : 0 < x) (v : 2 ∣ x) (r : 100 ≤ k) (e : X = x*k) :
    Ordinary (straight p v r e) := fun _ _ => rfl

def firstPartition : Partition n N (q*m^j) :=
  ofGrid a.initial a.pitch (dvd_mul_of_dvd_left a.spatial _) (a.large.trans a.lower)

def initialMesh : Mesh n N N (l*n*m^j) (q*m^j) (q*m^j) (l*m^j) :=
  ⟨a.firstPartition,a.firstPartition,
    straight (a.temporal_pos j) (dvd_mul_of_dvd_left a.temporal _)
      (a.large.trans a.lower) (by ring)⟩

def laterMesh (h : i < j) :
    Mesh m (q*m^(j-i)) (q*m^(j-i)) (l*m^(j-i))
      (q*m^(j-(i+1))) (q*m^(j-(i+1))) (l*m^(j-(i+1))) :=
  let b := straight (a.spatial_pos _) (dvd_mul_of_dvd_left a.spatial _) a.large (factor m h q)
  ⟨b,b,straight (a.temporal_pos _) (dvd_mul_of_dvd_left a.temporal _) a.large (factor m h l)⟩

def word := patternOf a.firstPartition

theorem period (i : ℕ) (t : ℤ) :
    a.word.p (t+(↑(m^(min i j)):ℤ)*(q*m^(j-i) : ℕ)) = a.word.p t + N := by
  rw [← Nat.cast_mul,spread]
  exact a.firstPartition.periodic.knot t

end RunPlan

end KSVacuum.Haar.Forest.Rect.Mesh
