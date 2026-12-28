import KSVacuum.EllipticCellEvaluation

/-!
# The local trace inequality stated directly for the assigned forms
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

theorem assigned_minimizer (r : Minimizes g f c Y W) (x : Site m) (d : Fin T) :
    assignedValue h p' hc e Y x (-d) =
      cellEnergy k c (cellSites g f N x) (W d) (W (d-1)) := by
  rw [assigned_value, (lifted_unique h p' hc e Y r).local_energy]

theorem assigned_sum :
    ∑ t, ∑ x, assignedValue h p' hc e Y x t = energy k c (lifted h p' hc e Y) := by
  rw [← Equiv.sum_comp (Equiv.neg (Fin T))]
  simp only [Equiv.neg_apply,assigned_value,energy_cells]

theorem assigned_trace (v : ColumnMass g m N) (b : ColumnMass f m N)
    (j : Site m) (t : Fin T) :
    let C := 8192*B * ∑ x ∈ box 1 7 j, assignedValue h p' hc e Y x t
    ‖magneticCurl 1 m (Y t) j‖^2 ≤ C ∧
    ∀ a : Fin 3, a ≠ 2 → ‖temporalCurl a (Y t) (Y (t+1)) j‖^2 ≤ C := by
  have q := lifted_trace h p' hc e Y v b j (-t)
  have u (x : Site m) := assigned_value h p' hc e Y x (-t)
  simp only [neg_neg] at q u
  simpa only [u] using q

theorem assigned_nonneg (x : Site m) (t : Fin T) :
    0 ≤ assignedValue h p' hc e Y x t := by
  have a := assigned_value h p' hc e Y x (-t)
  rw [neg_neg] at a
  rw [a]
  exact cellEnergy_nonneg hc ..

end KSVacuum.Uneven.Slab.Elliptic
