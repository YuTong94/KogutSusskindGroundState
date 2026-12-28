import KSVacuum.CellWaves

/-!
# A Lipschitz taper on every logarithm cube

Use the sup norm so the entire boundary layer is one difference of boxes.
-/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal KSVacuum.Haar InnerProductSpace
namespace KSVacuum.Atlas

variable {d : ℝ} {f g : Color → ℂ}
open Initialization Initialization.Cells
variable {S : ℕ} (hS : 2 ≤ S)
open Physical.Tensor
set_option maxRecDepth 5000

variable {v : ℝ} {p : Cell S} {x : Color}

def centre (p : Cell S) : Color := fun i => start (p i) + mesh S / 2

def ramp (v : ℝ) (p : Cell S) (x : Color) : ℝ :=
  min (max ((mesh S/2 - ‖x - centre p‖)/v) 0) 1

def core (v : ℝ) (p : Cell S) : Set Color :=
  univ.pi fun i => Ico (start (p i)+v) (start (p i)+mesh S-v)

theorem ramp_cont (v : ℝ) (p : Cell S) : Continuous (ramp v p) := by unfold ramp; fun_prop

theorem ramp_mem (v : ℝ) (p : Cell S) (x : Color) : ramp v p x ∈ Icc (0:ℝ) 1 :=
  ⟨le_min (le_max_right _ _) zero_le_one,min_le_right _ _⟩

theorem ramp_lip (hv : 0 < v) (p : Cell S) (x y : Color) :
    |ramp v p x - ramp v p y| ≤ ‖x-y‖ / v := by
  unfold ramp
  apply (abs_min_sub_min_le_max _ _ _ _).trans
  rw [sub_self,abs_zero,max_eq_left (abs_nonneg _)]
  apply (abs_max_sub_max_le_abs _ _ _).trans
  rw [← sub_div,abs_div,abs_of_pos hv,sub_sub_sub_cancel_left,abs_sub_comm]
  exact div_le_div_of_nonneg_right
    ((abs_norm_sub_norm_le (x - centre p) (y - centre p)).trans_eq
      (by rw [sub_sub_sub_cancel_right])) hv.le

theorem ramp_zero (hv : 0 < v) (hx : x ∉ cell p) : ramp v p x = 0 := by
  have a : mesh S/2 ≤ ‖x-centre p‖ := by
    by_contra! h
    apply hx
    intro i _
    have k := (norm_le_pi_norm (x - centre p) i).trans_lt h
    rw [Real.norm_eq_abs,Pi.sub_apply,abs_lt] at k
    unfold centre at k
    constructor <;> linarith
  unfold ramp
  rw [max_eq_right (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr a) hv.le),
    min_eq_left zero_le_one]

theorem core_sub (hv : 0 ≤ v) (p : Cell S) : core v p ⊆ cell p := by
  intro x hx i hi
  obtain ⟨a,b⟩ := hx i hi
  constructor <;> linarith

theorem ramp_one (hv : 0 < v) (hv' : 2*v ≤ mesh S) (hx : x ∈ core v p) : ramp v p x = 1 := by
  have h : ‖x - centre p‖ ≤ mesh S/2-v := by
    apply (pi_norm_le_iff_of_nonneg (by linarith)).mpr
    intro i
    rw [Real.norm_eq_abs,Pi.sub_apply,abs_le]
    obtain ⟨a,b⟩ := hx i (mem_univ i)
    unfold centre
    constructor <;> linarith
  exact min_eq_right ((one_le_div hv).mpr (by linarith) |>.trans (le_max_left _ _))

theorem core_meas (v : ℝ) (p : Cell S) : MeasurableSet (core v p) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ico

theorem core_volume (v : ℝ) (p : Cell S) :
    volume (core v p) = ENNReal.ofReal (mesh S-2*v)^3 := by
  have e (x : ℝ) : x+mesh S-v-(x+v) = mesh S-2*v := by ring
  simp [core,volume_pi_pi,Real.volume_Ico,e]

end KSVacuum.Atlas
