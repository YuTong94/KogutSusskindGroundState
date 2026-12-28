import KSVacuum.EllipticNull

/-!
# Assembling the physical solution from all time and link columns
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

/-- A unit impulse at forward time s.1, viewed in the backwards index d. -/
def sourceColumn (h : g.Regular m N) (p' : f.Regular m N) (hc : 0 < c) (e : scale c ≤ B)
    (s : Source T m) (d : Fin T) :=
  sampled h p' hc e s.2 0 (d+s.1)

def lifted (h : g.Regular m N) (p' : f.Regular m N) (hc : 0 < c) (e : scale c ≤ B)
    (Y : Fin T → Fields m) :=
  ∑ s : Source T m, Y s.1 s.2 • sourceColumn h p' hc e s

theorem source_reads (s : Source T m) (t : Fin T) :
    reads g f m (sourceColumn h p' hc e s) t = if s.1 = t then pulse s.2 else 0 := by
  rw [reads,sourceColumn,sampled_feasible,add_comm,← sub_eq_add_neg]
  simp only [sub_eq_zero]

theorem pulse_sum (X : Fields m) : ∑ i, X i • pulse i = X := by
  ext j
  rw [← pulse_inner j,inner_sum]
  simp only [inner_smul_right,pulse_inner]
  simp [pulse,EuclideanSpace.single,PiLp.single_apply]

theorem lifted_reads : reads g f m (lifted h p' hc e Y) = Y := by
  funext t
  rw [reads,lifted,Finset.sum_apply,Slice.field_sum,map_sum]
  have a := fun s => source_reads h p' hc e s t
  unfold reads at a
  simp only [Pi.smul_apply,Slice.field_smul,map_smul,a]
  rw [Fintype.sum_prod_type]
  rw [sum_eq_single t]
  · simpa using pulse_sum (Y t)
  · intro b _ hb
    simp [hb]
  simp

omit [NeZero m] [NeZero N] [NeZero T] in
theorem reads_zero (g f : AxisMap k) (m : ℕ) (r : reads g f m W = 0) (d : Fin T) :
    L g f N m (W d).field = 0 := by
  simpa only [reads,neg_neg,Pi.zero_apply] using congrFun r (-d)

theorem source_critical (s : Source T m) : Critical g f m c (sourceColumn h p' hc e s) := by
  intro W r
  let V := fun d => W (d-s.1)
  have b := ring_shift k c V (sampled h p' hc e s.2 0) s.1
  simp only [V,add_sub_cancel_right] at b
  unfold sourceColumn
  rw [b,sampled_polarization]
  simp only [reads_zero g f m r,inner_zero_left,sum_const_zero,mul_zero]

theorem lifted_critical : Critical g f m c (lifted h p' hc e Y) := by
  intro W r
  rw [← ringLinear_apply,lifted,map_sum]
  simp only [map_smul,ringLinear_apply,source_critical h p' hc e _ W r,smul_zero,sum_const_zero]

end KSVacuum.Uneven.Slab.Elliptic
