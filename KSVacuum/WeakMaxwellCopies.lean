import KSVacuum.WeakMaxwellInflate
import KSVacuum.VarianceSymmetryReplicatedValue
import KSVacuum.VarianceSymmetryCompatibility

/-!
# Repetition of the time mesh preserves the block map and each assigned cell value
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
variable (P : Mesh k N M T n m l)

def cycleMesh (q : ℕ) : Mesh k N M (T*q) n m (l*q) :=
  ⟨P.east,P.north,Mesh.copiedAxis P.time q⟩

theorem clocks (N M T q : ℕ) : Mesh.ParentTiling N M T N M (T*q) :=
  ⟨dvd_refl _,dvd_refl _,dvd_mul_right ..⟩

theorem cycled (q : ℕ) : Mesh.MeshTiling P (cycleMesh P q) :=
  ⟨clocks n m l q,clocks N M T q,rfl,rfl,rfl⟩

variable {q : ℕ} {Ω : GroupQ} (h : Ω^q = 1)
variable [NeZero N] [NeZero M] [NeZero T] [NeZero q]

include h
theorem periodic_charge (s : Valid D N M) {A : Edge N M T → ℍ} (sk : Linearized.Skew A)
    (x : Vert N M (T*q)) :
    Mesh.childQuadratic D (inflate q Ω A) x = bill D Ω A ((clocks N M T q).vertex x) := by
  rw [← bill_one,bill,unwind_first,periodize_inflate h,charge_project s Ω sk]
  have e := (clocks N M T q).vertex_project (root x)
  rw [root_projects] at e
  rw [e]

variable [NeZero n] [NeZero m] [NeZero l]

theorem read_inflate (A : Edge N M T → ℍ) :
    Linearized.read (cycleMesh P q) (inflate q Ω A) = inflate q Ω (read P Ω A) := by
  apply periodize_injective
  rw [← flat_read,periodize_inflate h,periodize_inflate h,unfold_read]
  rfl

theorem periodic_gather (s : Valid D N M) {A : Edge N M T → ℍ} (sk : Linearized.Skew A)
    (v : Vert n m (l*q)) :
    (cycleMesh P q).parentQuadratic D (inflate q Ω A) v =
      P.gather (bill D Ω A) ((clocks n m l q).vertex v) :=
  (cycled P q).gather (F := bill D Ω A) (Z := Mesh.childQuadratic D (inflate q Ω A))
    (periodic_charge h s sk) v

end KSVacuum.Haar.Forest.Rect.TreeChart.Twisted
