import KSVacuum.RootedJetGridLevel
import KSVacuum.RootedJetLadder
import KSVacuum.VarianceSymmetryParityPrediction

/-!
# A finite list of compatible grids with the actual scalar and tensor updates
-/

noncomputable section
open Filter Topology MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace ENNReal
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas Linearized TreeChart TreeChart.Series
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms
variable {X Y : ℕ} [NeZero X] [NeZero Y] {c B β α A C μ : ℝ}
variable {U V : GridLevel X Y c B β} (h : GridMove U V)

def GridMove.output (α A : ℝ) (G : Entries) : Entries :=
  h.P.parityEntries h.w α A (rateOf β) (matrixPrice B β) B U.D G

def GridMove.scalar (α A : ℝ) (G : Entries) (z : ℝ) : ℝ :=
  h.P.coverScalar h.w α A (rateOf β) (matrixPrice B β) B U.D G z

structure GridRun (X Y : ℕ) [NeZero X] [NeZero Y] (c B β : ℝ) (n : ℕ) where
  level : ℕ → GridLevel X Y c B β
  move : ∀ i, i < n → GridMove (level i) (level (i+1))

namespace GridRun
variable {n i : ℕ} (t : GridRun X Y c B β n)

/-- Outside the requested list, extend the recursion by the identity.
Only transfers with index strictly less than the run length enter any span. -/
def ladder (α A : ℝ) : CoverLadder where
  step i := if u : i < n then (t.move i u).transfer α A else
    ⟨1,id,fun x => {x},by simp,fun _ => 0⟩

def update (α A : ℝ) (i : ℕ) (G : Entries) : Entries :=
  if u : i < n then (t.move i u).output α A G else G

def lists (α A : ℝ) (G : Entries) : ℕ → Entries
  | 0 => G
  | i+1 => t.update α A i (lists α A G i)

def Fits (α A : ℝ) (l : ℕ) : Prop :=
  ∀ i, ∀ u : i < n, i < l → (t.move i u).Fits α A

theorem step_eq (e : i < n) :
    (t.ladder α A).step i = (t.move i e).transfer α A := by
  simp only [ladder,dite_eq_left e]

theorem update_eq (e : i < n) (G : Entries) :
    t.update α A i G = (t.move i e).output α A G := by
  simp only [update,dite_eq_left e]

theorem lists_next (e : i < n) (G : Entries) :
    t.lists α A G (i+1) = (t.move i e).output α A (t.lists α A G i) :=
  t.update_eq e _

end GridRun

end KSVacuum.Haar.Forest.Rect.Mesh
