import KSVacuum.WeakMaxwellOrbit
import KSVacuum.WeakMaxwellContinuous
import KSVacuum.RectHomotopyQuadratic

/-!
# Twisted sums of the actual assigned real cell forms
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.TreeChart.Twisted

open Oscillator.Colour
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow
variable {k N M T n m l : ℕ}
variable {d X Y : ℕ} {g f : Uneven.AxisMap d} {c γ J K B β : ℝ} {D : Responses g f c}

open Linearized

def component (W : Index → ℍ) (a : Fin 3) (e : Index) : ℂ := colour (W e) a

def charge (D : Responses g f c) (v : Energy.Lattice) (W : Index → ℍ) :=
  ∑ a, D.value v (component W a)

def bill (D : Responses g f c) (Ω : GroupQ) (A : Edge N M T → ℍ) (x : Vert N M T) :=
  charge D (root x) (unfoldField Ω A)

def total [NeZero N] [NeZero M] [NeZero T] (D : Responses g f c)
    (Ω : GroupQ) (A : Edge N M T → ℍ) :=
  ∑ x, bill D Ω A x

theorem component_coord (W : Index → ℍ) (a : Fin 3) (e : Index) :
    component W a e = ((2 * coord a (W e) : ℝ):ℂ) := rfl

theorem component_bound {W : Index → ℍ} {C : ℝ} (h : ∀ i, ‖W i‖ ≤ C) (a : Fin 3) :
    BoundedData (component W a) := by
  have hC := (norm_nonneg _).trans (h (0,0,0))
  refine ⟨2*C,by positivity,fun j => ?_⟩
  rw [component,Complex.norm_real]
  exact (colour_bound _ _).trans (mul_le_mul_of_nonneg_left (h j) (by norm_num))

theorem bill_one (D : Responses g f c) (A : Edge N M T → ℍ) (x : Vert N M T) :
    bill D 1 A x = Mesh.childQuadratic D A x := by
  rw [bill,unwind_first]
  rfl

variable [NeZero N] [NeZero M] [NeZero T]
variable (Ω : GroupQ) (A : Edge N M T → ℍ)

theorem unfold_norm (e : Index) :
    ‖unfoldField Ω A e‖ ≤ ‖A‖ := by
  rw [unfoldField,LinearIsometry.norm_map]
  exact norm_le_pi_norm A _

theorem total_one (D : Responses g f c) : total D 1 A = leading D A := by
  simp only [total,bill_one,Mesh.childQuadratic,leading]
  exact Finset.sum_comm

theorem total_nonneg (s : Assignment D γ J K) : 0 ≤ total D Ω A := by
  unfold total bill charge
  exact sum_nonneg fun x _ => sum_nonneg fun a _ =>
    s.positive (root x) _ (component_bound (unfold_norm Ω A) a)

end KSVacuum.Haar.Forest.Rect.TreeChart.Twisted
