import KSVacuum.EllipticCoverEnergyStrict

/-!
# The elastic equations on an arbitrary additive space-time grid
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open MeasureTheory Filter LinearMap
open scoped InnerProductSpace ComplexConjugate Topology
variable {n b d k N m L : ℕ} {i j : ℤ}
namespace Exhaustion

open scoped ENNReal
namespace Energy

variable {G H : Type} [AddCommGroup G] [AddCommGroup H]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (p < ∞)]
  {a c : ℝ} {u v : Signal G p} {e : Frame G}

abbrev VectorField (G : Type) (p : ℝ≥0∞) := Fin 3 → Signal G p

def grad (k : ℕ) (z : G) (u : Signal G p) := (k:ℂ) • (move z u - u)

def magnetic (e : Frame G) (k : ℕ) (X : VectorField G p) :=
  grad k e.x (X 1) - grad k e.y (X 0)

def electricX (e : Frame G) (k : ℕ) (X : VectorField G p) :=
  move e.time (X 0) - X 0 - grad k e.x (X 2)

def electricY (e : Frame G) (k : ℕ) (X : VectorField G p) :=
  move e.time (X 1) - X 1 - grad k e.y (X 2)

def numerator (e : Frame G) (k : ℕ) (c : ℝ) (X : VectorField G p) : VectorField G p :=
  let H := panel e k c (magnetic e k X)
  let a := electricX e k X
  let b := electricY e k X
  ![move (-e.time) a - a - grad k (-e.y) H,
    move (-e.time) b - b + grad k (-e.x) H,
    -(grad k (-e.x) a + grad k (-e.y) b)]

def operator (e : Frame G) (k : ℕ) (c : ℝ) (X : VectorField G p) : VectorField G p :=
  (c:ℂ)⁻¹ • numerator e k c X

theorem grad_sub (k : ℕ) (z : G) (u v : Signal G p) :
    grad k z (u-v) = grad k z u - grad k z v := by
  simp only [grad,map_sub,smul_sub]
  abel

theorem magnetic_sub (e : Frame G) (k : ℕ) (X Y : VectorField G p) :
    magnetic e k (X-Y) = magnetic e k X - magnetic e k Y := by
  simp only [magnetic,Pi.sub_apply,grad_sub]
  abel

theorem x_sub (e : Frame G) (k : ℕ) (X Y : VectorField G p) :
    electricX e k (X-Y) = electricX e k X - electricX e k Y := by
  simp only [electricX,Pi.sub_apply,grad_sub,map_sub]
  abel

theorem y_sub (e : Frame G) (k : ℕ) (X Y : VectorField G p) :
    electricY e k (X-Y) = electricY e k X - electricY e k Y := by
  simp only [electricY,Pi.sub_apply,grad_sub,map_sub]
  abel

theorem operator_sub (e : Frame G) (k : ℕ) (c : ℝ) (X Y : VectorField G p) :
    operator e k c (X-Y) = operator e k c X - operator e k c Y := by
  rw [operator,operator,operator,← smul_sub]
  congr 1
  funext i
  fin_cases i <;>
    simp [numerator,magnetic_sub,x_sub,y_sub,panel_sub,grad_sub] <;> abel

theorem grad_left (k : ℕ) (z : G) (u v : Signal G 2) :
    ⟪grad k z u,v⟫_ℂ = ⟪u,grad k (-z) v⟫_ℂ := by
  simp only [grad,inner_smul_left,inner_smul_right,inner_sub_left,inner_sub_right,
    move_left,map_natCast]

end Energy

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
