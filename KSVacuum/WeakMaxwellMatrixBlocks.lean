import KSVacuum.WeakMaxwellBernstein
import KSVacuum.WeakMaxwellMatrix

/-!
# Agreement of the matrix and quaternion windings through every step
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Physical.FixedBox.Fundamental

open UniformGap.MatrixModel Haar
open scoped ComplexConjugate

variable {N M K m : ℕ}

def smooth (A : Mat) := (denominator (magnitude A))⁻¹ • A

def coarsen (g : Grid N K) (A : LinksMat) : LinksMat :=
  fun v i => smooth (average g A v i)

def reductions {N M : ℕ} (p : Plan N M) (A : LinksMat) : LinksMat :=
  match p with
  | .done => A
  | .step g tail => reductions tail (coarsen g A)

theorem coarsen_image (g : Grid N K) (U : Links) :
    coarsen g (imageOf U) = imageOf (g.block Smoothing.profile U) := by
  funext v i
  rw [coarsen,smooth,average_image,denominator_eq,magnitude_encode]
  rw [imageOf,Grid.block,Smoothing.normalize_eq,map_smul]

theorem reductions_image (p : Plan N M) (U : Links) :
    reductions p (imageOf U) = imageOf (p.reduce Smoothing.profile U) := by
  induction p generalizing U with
  | done => rfl
  | step g tail ih => rw [reductions,Plan.reduce,coarsen_image,ih]

/-- Physical link matrices in the defining SU(2) representation. -/
abbrev ConfigSU (N : ℕ) := Haar.Edge N → SU

def toSU (U : Config N) : ConfigSU N := fun e => representation (U e)

variable [NeZero N] (hm : 1 < m)

def lifted (V : ConfigSU N) : LinksMat :=
  fun v i => (V (lattice (NeZero.pos N) v,i)).val

theorem lifted_toSU (U : Config N) :
    lifted (toSU U) = imageOf (field (NeZero.pos N) U) := rfl

def periodMatrix (V : ConfigSU N) (i : Axis) :=
  let p := Plan.manuscript m hm N
  along (reductions p.2 (lifted V)) 0 i p.1

theorem period_toSU (U : Config N) (i : Axis) :
    periodMatrix hm (toSU U) i = encode (periods hm U i) := by
  dsimp only [periodMatrix]
  rw [lifted_toSU,reductions_image,along_image]
  rfl

def pinMatrix (V : ConfigSU N) :=
  loopLoss (periodMatrix hm V .x) + loopLoss (periodMatrix hm V .y)

theorem pin_toSU (U : Config N) :
    pinMatrix hm (toSU U) = pin (NeZero.pos N) hm U := by
  rw [pinMatrix,period_toSU,period_toSU,loss_encode,loss_encode,pin_periods,mul_add]

end KSVacuum.Physical.FixedBox.Fundamental
