import KSVacuum.EllipticTrialFaces

/-!
# Identification of the circulation coefficients with constrained path minima
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open scoped InnerProductSpace ComplexConjugate
open LinearMap
variable {k m N : ℕ} [NeZero m] [NeZero N] {g f : AxisMap k}
variable {D : ℂ} {B c t α H : ℝ} (h : g.Regular m N) (p' : f.Regular m N)
  (a : Parameters D c t B)
variable {T : ℕ} {i j : Link m}
variable {β : ℝ} {z : Site N}
variable (hc : 0 < c) (e : scale c ≤ B)
variable [NeZero T]
variable {S W : Fin T → Slice N} (Y : Fin T → Fields m)
variable {r l : ℕ} [NeZero l] (J : Readback r N l) {R : ℝ} {A : Paths k c W}

theorem lifted_least : LeastAction g f Y (arcs k c (lifted h p' hc e Y)) :=
  (lifted_minimizes h p' hc e Y).least hc

theorem least_sum (q : LeastAction g f Y A) :
    ∑ t, ∑ x, assignedValue h p' hc e Y x t = totalAction A := by
  rw [assigned_sum,q.equality hc]
  have a := q.minimizes hc
  have b := lifted_minimizes h p' hc e Y
  exact le_antisymm (b.2 W a.1) (a.2 _ b.1)

theorem least_space (q : LeastAction g f Y A) (w : Level k r R)
    (d : Fin T) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (A d).spatialFace J t = J.spatialFace k c t (lifted h p' hc e Y d)
      (lifted h p' hc e Y (d-1)) := by
  rw [q.spatial_face J hc d ht]
  exact (lifted_unique h p' hc e Y (q.minimizes hc)).spatial J w d ht

theorem least_time (q : LeastAction g f Y A) (w : Level k r R)
    (d : Fin T) {a : Fin 3} (ha : a ≠ 2) (ht : 0 ≤ t) (hr : t+R ≤ 1) :
    (A d).temporalFace J R t a = J.temporalFace k c R t a (lifted h p' hc e Y d)
      (lifted h p' hc e Y (d-1)) := by
  rw [q.temporal_face J hc d ha w.radius ht hr]
  exact (lifted_unique h p' hc e Y (q.minimizes hc)).temporal J w d ha ht hr

def singleSource (s : Source T m) (t : Fin T) := if s.1 = t then pulse s.2 else 0

theorem source_least (s : Source T m) :
    LeastAction g f (singleSource s) (arcs k c (sourceColumn h p' hc e s)) :=
  ((source_critical h p' hc e s).minimizes hc (funext (source_reads h p' hc e s))).least hc

theorem source_unique (s : Source T m) (q : LeastAction g f (singleSource s) A) :
    SameCurvature k c W (sourceColumn h p' hc e s) :=
  same_of_zero hc ((source_critical h p' hc e s).zero_difference hc
    (source_least h p' hc e s).1 (q.minimizes hc))

theorem space_at_minimum (s : Source T m) (q : LeastAction g f (singleSource s) A)
    (w : Level k r R) (ht : t ∈ Set.Icc (0:ℝ) 1) (j : Site l) :
    (A 0).spatialFace J t j = spaceEntry h p' hc e J j t s.1 s.2 := by
  rw [q.spatial_face J hc 0 ht,(source_unique h p' hc e s q).spatial J w 0 ht]
  simp only [spaceEntry,sourceColumn,zero_add,zero_sub,neg_add_eq_sub]

theorem time_at_minimum (s : Source T m) (q : LeastAction g f (singleSource s) A)
    (w : Level k r R) {a : Fin 3} (ha : a ≠ 2) (ht : 0 ≤ t) (hr : t+R ≤ 1) (j : Site l) :
    (A 0).temporalFace J R t a j = timeEntry h p' hc e J j R t a s.1 s.2 := by
  rw [q.temporal_face J hc 0 ha w.radius ht hr,
    (source_unique h p' hc e s q).temporal J w 0 ha ht hr]
  simp only [timeEntry,sourceColumn,zero_add,zero_sub,neg_add_eq_sub]

end KSVacuum.Uneven.Slab.Elliptic
