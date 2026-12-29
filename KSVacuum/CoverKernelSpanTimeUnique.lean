import KSVacuum.CoverKernelSpanTimeFaces
import KSVacuum.RootedJetReadSlot

/-!
# Every lifted tree-slot reading is fixed by the parent field
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas Linearized Linearized.Span
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms
variable {k n m l N M T X Y d : ℕ} (P : Mesh k N M T n m l)
  [NeZero n] [NeZero m] [NeZero N] [NeZero M] [NeZero X] [NeZero Y]
  {g f : AxisMap d} {c B β : ℝ}
open TreeChart TreeChart.Series
open scoped Quaternion
variable [NeZero T] [NeZero l] {D : Responses g f c}
  {R : Edge n m l → Color} {A H : Edge N M T → ℍ}
  (s : P.StepData g f X Y c B β)
  (h : LeastLift P D R A) (t : LeastLift P D R H)

include s h t

theorem StepData.least_difference (x : Vert N M T) (i j : Fin 3) :
    ‖curl x i j (A-H)‖ ≤ 0 := by
  have sub (i j : Fin 3) : curl x i j (A-H) = curl x i j A - curl x i j H := by
    simp only [curl,Pi.sub_apply]
    abel
  have ra : ∀ e, (A e).re = 0 := h.1
  have rh : ∀ e, (H e).re = 0 := t.1
  have face (i j : Fin 3) (e : ∀ a, colour (curl x i j A) a = colour (curl x i j H) a) :
      ‖curl x i j (A-H)‖ ≤ 0 := by
    rw [sub]
    apply from_colour _ (by simp [curl,ra,rh])
    intro a
    rw [colour_sub,e,sub_self,abs_zero]
  have mag := face 0 1 (fun a => (s.least_faces P h t x a).1)
  have elec (i : Fin 3) (hi : i ≠ 2) := face 2 i (fun a => (s.least_faces P h t x a).2 i hi)
  have rev (i j : Fin 3) : ‖curl x i j (A-H)‖ = ‖curl x j i (A-H)‖ := norm_sub_rev ..
  fin_cases i <;> fin_cases j
  · simp [curl]
  · exact mag
  · rw [rev]; exact elec 0 (by decide)
  · rw [rev]; exact mag
  · simp [curl]
  · rw [rev]; exact elec 1 (by decide)
  · exact elec 0 (by decide)
  · exact elec 1 (by decide)
  · simp [curl]

theorem StepData.least_reading (v : Exhaustion.Energy.Lattice) (i : Series.Slot) :
    readSlot N M T v i A = readSlot N M T v i H := by
  have sk : Linearized.Skew (A-H) := by
    intro e
    simp [h.1 e,t.1 e]
  have q := exponential_tangent (colourField (A-H))
  rw [imaginary_colourField _ sk] at q
  have b := circulation_sharp (project N M T v) _ i.1.2.1 i.2 q
    (fun x _ => s.least_difference P h t x) (in_radius v i.1).1 le_rfl
  apply sub_eq_zero.mp
  rw [←map_sub]
  apply abs_nonpos_iff.mp
  change |(TreeChart.reading v (A-H) i.2 i.1).re| ≤ 0
  rw [TreeChart.reading,Complex.ofReal_re]
  simpa only [mul_zero] using b

end KSVacuum.Haar.Forest.Rect.Mesh
