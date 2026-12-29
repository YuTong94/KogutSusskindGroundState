import KSVacuum.CoverKernelRunLevels

/-!
# Successive physical grids from the same initial spatial word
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

omit [NeZero N] in
theorem initial_time (t : ℤ) : a.initialMesh.time.axis.t t = t*n :=
  straight_axis (X := l*n*m^j) (a.temporal_pos j) (dvd_mul_of_dvd_left a.temporal _)
    (a.large.trans a.lower) (by ring) t

omit [NeZero N] in
theorem later_time (h : i < j) (t : ℤ) : (a.laterMesh h).time.axis.t t = t*m :=
  straight_axis (a.temporal_pos _) (dvd_mul_of_dvd_left a.temporal _) a.large (factor m h l) t

omit [NeZero N] in
theorem later_space (h : i < j) (t : ℤ) : (a.laterMesh h).east.axis.t t = t*m :=
  straight_axis (a.spatial_pos _) (dvd_mul_of_dvd_left a.spatial _) a.large (factor m h q) t

private theorem width {k X x T t d b b' : ℕ} [NeZero X] [NeZero x]
    {P : Mesh k X X T x x t} {g : AxisMap d} (u : Pattern n)
    (p : 0 < b) (p' : 0 < b') (e : b' = b)
    (v : P.GridStep g g (u.axis p) (u.axis p) N N c B β) :
    P.GridStep g g (u.axis p') (u.axis p') N N c B β := by
  subst b'
  exact v

def startMove :
    GridMove (a.microscopic hc sf r₀ small) (a.retained hc sf r₀ small 0) where
  k := n
  w := window a.n_pos
  P := a.initialMesh
  step := by
    let : NeZero (q*m^j) := ⟨(a.spatial_pos j).ne'⟩
    exact width a.word one_pos (pow_pos a.m_pos (min 0 j)) (by simp)
      (a.initialMesh.first_grid hc sf r₀ small (fun _ _ => rfl) (fun _ _ => rfl)
        a.initial_time (by ring))
  time := fun _ _ => rfl

def laterMove (h : i < j) :
    GridMove (a.retained hc sf r₀ small i) (a.retained hc sf r₀ small (i+1)) where
  k := m
  w := window a.m_pos
  P := a.laterMesh h
  step := by
    let : NeZero (q*m^(j-i)) := ⟨(a.spatial_pos _).ne'⟩
    let : NeZero (q*m^(j-(i+1))) := ⟨(a.spatial_pos _).ne'⟩
    let : NeZero (m^(min i j)) := ⟨(pow_pos a.m_pos _).ne'⟩
    have p := pow_pos a.m_pos (min i j)
    have r := Nat.mul_pos a.m_pos p
    have e : m^(min (i+1) j) = m * m^(min i j) := by
      rw [min_eq_left h,min_eq_left h.le,pow_succ']
    exact width a.word r (pow_pos a.m_pos _) e
      ((a.laterMesh h).next_grid hc sf r₀ small a.word a.word p (a.period i) (a.period i)
        (fun _ _ => rfl) (fun _ _ => rfl) (a.later_time h) (factor m h l)
        (a.later_space h) (a.later_space h) r)
  time := fun _ _ => rfl

end RunPlan

end KSVacuum.Haar.Forest.Rect.Mesh
