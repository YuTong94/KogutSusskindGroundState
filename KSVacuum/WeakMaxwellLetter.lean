import KSVacuum.WeakMaxwellSeam
import KSVacuum.FreeAction
import KSVacuum.UpperTests

/-!
# The three angular letters and their normalized real colour projections
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.TreeChart.Twisted

open Weak Weak.TerminalChart Oscillator.Colour
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow
variable {L n : ℕ} [NeZero n] (hl : 0 < L) (Ω : GroupQ) (z : Coordinates.Space hl (Fin n))

open Linearized

def coord (a : Fin 3) : ℍ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap ({
    toFun := fun q => ![q.imI,q.imJ,q.imK] a
    map_add' := by intro x y; fin_cases a <;> simp
    map_smul' := by intro r x; fin_cases a <;> simp
  } : ℍ →ₗ[ℝ] ℝ)

theorem coord_eq (a : Fin 3) (q : ℍ) : coord a q = colour ((1/2:ℝ) • q) a := by
  change ![q.imI,q.imJ,q.imK] a = _
  fin_cases a <;> simp [colour]

theorem coord_bound (a : Fin 3) (q : ℍ) : ‖coord a q‖ ≤ ‖q‖ := by
  rw [coord_eq]
  refine (colour_bound _ _).trans_eq ?_
  rw [norm_smul_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  ring

theorem coords (q : ℍ) (h : q.re = 0) :
    ∑ a, ‖(coord a q : ℂ)‖^2 = ‖q‖^2 := by
  simp only [Complex.norm_real,Real.norm_eq_abs,sq_abs,coord_eq]
  rw [colour_sq _ (by simp [h]),norm_smul_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  ring

def letter (e : Index) := turn (sheet n Ω e.1)
  (![Coordinates.spatial hl z (layer n e.1) e.2.2 .x,
     Coordinates.spatial hl z (layer n e.1) e.2.2 .y,
     Coordinates.temporal hl z (layer n e.1) e.2.2] e.2.1)

theorem letter_skew (e : Index) : (letter hl Ω z e).re = 0 := by
  rcases e with ⟨t,i,v⟩
  rw [letter,turn_re]
  fin_cases i
  · exact Coordinates.spatial_angular hl z _ _ _
  · exact Coordinates.spatial_angular hl z _ _ _
  exact temporal_skew hl z _ _

theorem letter_le (e : Index) : ‖letter hl Ω z e‖ ≤ ‖z‖ := by
  rcases e with ⟨t,i,v⟩
  rw [letter,LinearIsometry.norm_map]
  fin_cases i
  · exact Coordinates.spatial_bound hl z _ _ _
  · exact Coordinates.spatial_bound hl z _ _ _
  exact Coordinates.temporal_bound hl z _ _

def data (a : Fin 3) : Index → ℂ := fun e => coord a (letter hl Ω z e)

theorem data_bound (a : Fin 3) (e : Index) : ‖data hl Ω z a e‖ ≤ ‖z‖ := by
  rw [data,Complex.norm_real]
  exact (coord_bound _ _).trans (letter_le ..)

theorem data_bounded (a : Fin 3) : BoundedData (data hl Ω z a) :=
  ⟨‖z‖,norm_nonneg _,data_bound hl Ω z a⟩

end KSVacuum.Haar.Forest.Rect.TreeChart.Twisted
