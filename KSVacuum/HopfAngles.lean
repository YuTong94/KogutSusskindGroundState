import KSVacuum.HopfUniform
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Polar representation of a unit quaternion including both degenerate circles
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Quaternion unitInterval
namespace KSVacuum.Quadrature.Hopf
open Haar

set_option maxRecDepth 8000

open Real

def pair (u : I) (x y : ℝ) : ℍ :=
  ⟨√(u:ℝ) * cos x,√(u:ℝ) * sin x,√(1-(u:ℝ)) * cos y,√(1-(u:ℝ)) * sin y⟩

theorem pair_unit (u : I) (x y : ℝ) : ‖pair u x y‖ = 1 := by
  have e : ‖pair u x y‖^2 = 1 := by
    rw [norm_components]
    simp only [pair,mul_pow,sq_sqrt u.2.1,sq_sqrt (sub_nonneg.mpr u.2.2)]
    linear_combination (u:ℝ) * sin_sq_add_cos_sq x + (1-(u:ℝ)) * sin_sq_add_cos_sq y
  nlinarith [norm_nonneg (pair u x y)]

def point (u : I) (x y : ℝ) := Haar.unit (pair u x y) (pair_unit u x y)

@[fun_prop] theorem continuous_point {X : Type*} [TopologicalSpace X] {u : X → I} {x y : X → ℝ}
    (hu : Continuous u) (hx : Continuous x) (hy : Continuous y) :
    Continuous (fun z => point (u z) (x z) (y z)) := by
  apply Continuous.subtype_mk
  apply continuous_four <;> fun_prop

theorem of_pair {x y u : ℝ} (h : u = x^2 + y^2) :
    ∃ α, √u*cos α = x ∧ √u*sin α = y := by
  let z : ℂ := ⟨x,y⟩
  have k : √u = ‖z‖ := by
    rw [h,Complex.norm_def,Complex.normSq_apply]
    simp only [z,sq]
  rw [k]
  exact ⟨z.arg,Complex.norm_mul_cos_arg z,Complex.norm_mul_sin_arg z⟩

theorem parametrize (q : GroupQ) : ∃ x y, q = point (radius q) x y := by
  obtain ⟨x,h,k⟩ := of_pair (show (radius q:ℝ) = a q^2 + b q^2 from rfl)
  obtain ⟨y,l,m⟩ := of_pair (show 1-(radius q:ℝ) = c q^2 + d q^2 from second q)
  refine ⟨x,y,Subtype.ext ?_⟩
  change reprQ q = pair _ _ _
  ext
  · exact h.symm
  · exact k.symm
  · exact l.symm
  · exact m.symm

def turn (x : ℝ) := point 1 x 0

theorem turn_val (x : ℝ) : reprQ (turn x) = ⟨cos x,sin x,0,0⟩ := by
  change pair 1 x 0 = _
  simp [pair]

@[fun_prop] theorem continuous_turn : Continuous turn := by
  unfold turn
  exact continuous_point continuous_const continuous_id continuous_const

theorem turn_left (u : I) (s x y : ℝ) :
    turn s * point u x y = point u (x+s) (y+s) := by
  apply Subtype.ext
  change reprQ (_ * _) = pair _ _ _
  rw [map_mul,turn_val]
  change _ * pair _ _ _ = _
  ext <;> simp [pair,cos_add,sin_add] <;> ring

theorem turn_right (u : I) (s x y : ℝ) :
    point u x y * turn s = point u (x+s) (y-s) := by
  apply Subtype.ext
  change reprQ (_ * _) = pair _ _ _
  rw [map_mul,turn_val]
  change pair _ _ _ * _ = _
  ext <;> simp [pair,cos_add,sin_add,sin_sub,cos_sub] <;> ring

end KSVacuum.Quadrature.Hopf
