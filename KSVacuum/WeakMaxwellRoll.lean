import KSVacuum.WeakMaxwellStep

/-!
# The rotated action of one period on a larger ordinary time circle
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.TreeChart.Twisted

open Oscillator.Colour
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow
variable {k N M T n m l : ℕ}
variable {q : ℕ} (T : ℕ) (Ω : GroupQ) (j : ℤ) (A : Edge N M (T*q) → ℍ)

def periodMove (T N M : ℕ) (j : ℤ) := Energy.stride T N M (j,0)

def roll (e : Edge N M (T*q)) : ℍ :=
  turn ((Ω ^ j)⁻¹) (A (e.1+project N M (T*q) (periodMove T N M j),e.2))

theorem roll_skew (sk : Linearized.Skew A) : Linearized.Skew (roll T Ω j A) := by
  intro e
  rw [roll,turn_re]
  exact sk _

theorem projected_add (x z : Energy.Lattice) :
    project N M T (x+z) = project N M T x + project N M T z := by
  simp [project]

theorem roll_cover (e : Index) :
    periodize (roll T Ω j A) e =
      turn ((Ω ^ j)⁻¹) (periodize A (Energy.offset (periodMove T N M j) e)) := by
  rw [periodize,roll,periodize,offset_origin,projected_add]
  rfl

theorem roll_covariant (e : Index) :
    periodize A (Energy.offset (periodMove T N M j) e) =
      turn (Ω ^ j) (periodize (roll T Ω j A) e) := by
  rw [roll_cover,← turn_comp,mul_inv_cancel,turn_one]

variable [NeZero N] [NeZero M] [NeZero T] [NeZero q]

theorem roll_bound : ‖roll T Ω j A‖ ≤ ‖A‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun e => ?_
  rw [roll,LinearIsometry.norm_map]
  exact norm_le_pi_norm _ _

theorem roll_inflate (h : Ω^q = 1) (B : Edge N M T → ℍ) :
    roll T Ω j (inflate q Ω B) = inflate q Ω B := by
  apply periodize_injective
  funext e
  rw [roll_cover,periodize_inflate h,periodMove,winding B Ω (j,0) e]
  change turn ((Ω ^ j)⁻¹) (turn (Ω ^ j) _) = _
  rw [← turn_comp,inv_mul_cancel,turn_one]

variable {T} (P : Mesh k N M T n m l)
variable [NeZero n] [NeZero m] [NeZero l]

omit [NeZero N] [NeZero M] [NeZero T] in
theorem roll_read :
    Linearized.read (cycleMesh P q) (roll T Ω j A) =
      roll l Ω j (Linearized.read (cycleMesh P q) A) := by
  apply periodize_injective
  funext e
  rw [roll_cover,← flat_read,← flat_read]
  have d : Mesh.TimeMove (cycleMesh P q) (periodMove l n m j) (periodMove T N M j) :=
    ⟨(meshStride P (j,0)).east,(meshStride P (j,0)).north,(meshStride P (j,0)).time⟩
  have a := moved_read (R := (turn (Ω^j)).toLinearMap) (roll_covariant T Ω j A)
    (cycleMesh P q) d e
  change _ = turn ((Ω^j)⁻¹) _
  rw [a]
  exact (show turn ((Ω^j)⁻¹) (turn (Ω^j) _) = _ by
    rw [← turn_comp,inv_mul_cancel,turn_one]).symm

end KSVacuum.Haar.Forest.Rect.TreeChart.Twisted
