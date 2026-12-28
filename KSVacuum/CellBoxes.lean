import KSVacuum.HaarWave
import KSVacuum.SuccessRecord

/-!
# The exact logarithm cells of the digit sampler
-/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal KSVacuum.Haar InnerProductSpace
namespace KSVacuum.Atlas

variable {d : ℝ} {f g : Color → ℂ}
open Initialization Initialization.Cells
set_option maxRecDepth 5000
variable {S : ℕ} (hS : 2 ≤ S)

def mesh (S : ℕ) := 1/(4*(S:ℝ)^100)
def reach (S : ℕ) := 1/(8*(S:ℝ))
def start (i : Fin (grid S)) := (i.val : ℝ) * mesh S - reach S
def cell (p : Cell S) : Set Color :=
  univ.pi (fun j => Ico (start (p j)) (start (p j) + mesh S))

include hS in
theorem mesh_pos : 0 < mesh S := by
  have : 0 < S := by omega
  unfold mesh
  positivity

include hS in
theorem chart_location (x : ℝ) :
    locate (grid S) (x*S) = (x + reach S) / mesh S := by
  have : 0 < S := by omega
  unfold locate grid reach mesh
  push_cast
  field_simp
  ring

theorem geometric_bin (x : ℝ) (i : Fin (grid S)) :
    (chartGrid hS).digit x = i.castSucc ↔ x ∈ Ico (start i) (start i + mesh S) := by
  change bin (grid S) (x*S) = i.castSucc ↔ _
  have hp := mesh_pos hS
  have a : bin (grid S) (x*S) = i.castSucc ↔
      (i.val:ℝ) ≤ locate (grid S) (x*S) ∧ locate (grid S) (x*S) < i.val+1 := by
    constructor
    · intro e
      have k := bin_interval (K := grid S) (x*S) (by rw [e]; exact i.isLt)
      rw [e] at k
      exact k
    · intro h
      have h0 := (Nat.cast_nonneg i.val).trans h.1
      rw [bin,ite_eq_left h0,(Nat.floor_eq_iff h0).mpr h]
      exact Fin.ext (min_eq_left i.isLt.le)
  rw [a,chart_location hS,le_div_iff₀ hp,div_lt_iff₀ hp,mem_Ico,start]
  constructor <;> rintro ⟨l,r⟩ <;> constructor <;> linarith

theorem cell_iff (p : Cell S) (x : Color) :
    x ∈ cell p ↔ ∀ i, (chartGrid hS).digit (x i) = (p i).castSucc := by
  simp only [cell,Set.mem_univ_pi,geometric_bin hS]

theorem cell_meas (p : Cell S) : MeasurableSet (cell p) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ico

theorem cell_volume (p : Cell S) : volume (cell p) = ENNReal.ofReal (mesh S)^3 := by
  simp [cell,volume_pi_pi,Real.volume_Ico]

include hS in
theorem cell_unique {p q : Cell S} {x : Color} (hp : x ∈ cell p) (hq : x ∈ cell q) : p = q := by
  ext j
  have e := ((cell_iff hS p x).mp hp j).symm.trans ((cell_iff hS q x).mp hq j)
  exact congrArg (@Fin.val (grid S+1)) e

include hS in
theorem cell_radius {p : Cell S} {x : Color} (hx : x ∈ cell p) : ‖x‖ ≤ reach S := by
  have h : 0 < S := by omega
  have t : (grid S:ℝ) * mesh S = 2*reach S := by
    unfold grid mesh reach
    push_cast
    field_simp
    norm_num
  apply (pi_norm_le_iff_of_nonneg (by unfold reach; positivity)).mpr
  intro i
  rw [Real.norm_eq_abs,abs_le]
  obtain ⟨l,r⟩ := hx i (mem_univ i)
  unfold start at l r
  have e : ((p i).val:ℝ) + 1 ≤ grid S := by exact_mod_cast (p i).isLt
  constructor
  · linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (p i).val) (mesh_pos hS).le]
  · linarith [mul_le_mul_of_nonneg_right e (mesh_pos hS).le]

end KSVacuum.Atlas
