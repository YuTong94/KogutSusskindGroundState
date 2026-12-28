import KSVacuum.EllipticSuperposition

/-!
# Minimization and uniqueness modulo zero energy for every cyclic input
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

theorem lifted_minimizes : Minimizes g f c Y (lifted h p' hc e Y) :=
  (lifted_critical h p' hc e Y).minimizes hc (lifted_reads h p' hc e Y)

theorem lifted_excess (q : reads g f m W = Y) :
    energy k c W = energy k c (lifted h p' hc e Y) +
      energy k c (W-lifted h p' hc e Y) :=
  (lifted_critical h p' hc e Y).split (q.trans (lifted_reads h p' hc e Y).symm)

theorem lifted_unique (q : Minimizes g f c Y W) :
    SameCurvature k c W (lifted h p' hc e Y) :=
  same_of_zero hc ((lifted_critical h p' hc e Y).zero_difference hc
    (lifted_reads h p' hc e Y) q)

include h p' hc e in
theorem minimizer_cells (q : Minimizes g f c Y W) (r : Minimizes g f c Y S)
    (Z : Finset (Site N)) (d : Fin T) :
    cellEnergy k c Z (W d) (W (d-1)) = cellEnergy k c Z (S d) (S (d-1)) :=
  ((lifted_unique h p' hc e Y q).local_energy Z d).trans
    ((lifted_unique h p' hc e Y r).local_energy Z d).symm

omit [NeZero T] [NeZero m] [NeZero N] in
theorem reads_at (q : reads g f m W = Y) (d : Fin T) :
    L g f N m (W d).field = Y (-d) := by
  simpa only [reads,neg_neg] using congrFun q (-d)

theorem lifted_trace (v : ColumnMass g m N) (b : ColumnMass f m N)
    (j : Site m) (d : Fin T) :
    let S := lifted h p' hc e Y
    let C := 8192*B * ∑ x ∈ box 1 7 j, cellEnergy k c (cellSites g f N x) (S d) (S (d-1))
    ‖magneticCurl 1 m (Y (-d)) j‖^2 ≤ C ∧
    ∀ a : Fin 3, a ≠ 2 → ‖temporalCurl a (Y (-d)) (Y (-d+1)) j‖^2 ≤ C := by
  have q := lifted_reads h p' hc e Y
  rw [show -d+1 = -(d-1) by abel]
  exact cell_trace h p' v b hc e j (reads_at Y q d) (reads_at Y q (d-1))

end KSVacuum.Uneven.Slab.Elliptic
