import KSVacuum.PhysicalPinnedPlan
import KSVacuum.PhysicalPinnedTent
import KSVacuum.PhysicalPinnedMatrixPotential

/-!
# The pin with explicit floor knots and tent weights

Write each link as a matrix. Intermediate matrices need not be unitary.
The last connector uses the adjoint even when that differs from inversion.
-/

noncomputable section
open Finset MeasureTheory
namespace KSVacuum.Physical.FixedBox.Spatial

open UniformGap.MatrixModel Fundamental
variable {m N K M : ℕ}

/-- The transported mean before smoothing. The floor division on the
integer cover extends the unequal grid periodically in both directions. -/
def weighted (N K : ℕ) (A : LinksMat) (v : Site) (i : Axis) : Mat :=
  let d := N / K
  let k := fun j : ℤ => j * N / K
  let a := (k v.1,k v.2)
  let j := Grid.index v i
  let b := k (j+1) - k j
  ∑ p ∈ offsets d, (tent d p.1 * tent d p.2) •
    (connect A a p * signed A (a+p) i b * star (connect A (move a i b) p))

theorem weighted_eq (g : Grid N K) (A : LinksMat) (v : Site) (i : Axis) :
    weighted N K A v i = average g A v i :=
  (tent_average g.pitch (transport A (g.anchor v) i (g.span v i))).symm

/-- Radial smoothing after the average, with the degree-ten polynomial
in the transition region. -/
def step (N K : ℕ) (A : LinksMat) : LinksMat := fun v i =>
  let Y := weighted N K A v i
  (denominator (Real.sqrt ((star Y * Y).trace.re / 2)))⁻¹ • Y

theorem step_eq (g : Grid N K) (A : LinksMat) : step N K A = coarsen g A := by
  funext v i
  simp only [step,weighted_eq g,coarsen,Fundamental.smooth,Fundamental.magnitude]

def applyPlan {N M : ℕ} (r : Plan N M) (A : LinksMat) : LinksMat :=
  match r with
  | .done => A
  | @Plan.step n k _ _ rest => applyPlan rest (step n k A)

theorem applyPlan_eq (r : Plan N M) (A : LinksMat) :
    applyPlan r A = reductions r A := by
  induction r generalizing A with
  | done => rfl
  | step g rest ih => rw [applyPlan,reductions,step_eq g,ih]

variable [NeZero N] (hm : 1 < m)

/-- The two positive periods begin at the origin of the final grid. -/
def windingPin (V : ConfigSU N) :=
  let p := Plan.manuscript m hm N
  let Y := fun i => along (applyPlan p.2 (lifted V)) 0 i p.1
  loopLoss (Y .x) + loopLoss (Y .y)

theorem windingPin_eq (V : ConfigSU N) : windingPin hm V = pinMatrix hm V := by
  simp only [windingPin,applyPlan_eq,pinMatrix,periodMatrix]

/-- This is the actual potential in the electric coefficient equations,
transported to the product Haar space in fundamental matrix coordinates. -/
theorem action_ae (x u : ℝ) (v : Hilbert N) :
    ∀ᵐ V ∂matrixLaw N, coordinates N (multiplier (NeZero.pos N) hm x u v) V =
      (((2*(N:ℝ)^2 * magneticSum V + u * windingPin hm V)/x : ℝ) : ℂ) *
        coordinates N v V := by
  simp only [windingPin_eq]
  exact matrix_multiplier_ae hm x u v

end KSVacuum.Physical.FixedBox.Spatial
