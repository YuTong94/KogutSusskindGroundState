import KSVacuum.VarianceSymmetryMeshes
import KSVacuum.RectTensorList

/-!
# Tree holonomy under deck shifts and rectangular period projections
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas TreeChart TreeChart.Series
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow
variable {N M T N' M' T' k d : ℕ}
  {φ : Vert N' M' T' → Vert N M T}
  {U : Edge N M T → GroupQ} {x : Vert N' M' T'} {i : Fin 3}

def MovesEdges (φ : Vert N' M' T' → Vert N M T) :=
  ∀ x i, φ (x+step i) = φ x + step i

def mapLinks (φ : Vert N' M' T' → Vert N M T) (e : Edge N' M' T') : Edge N M T :=
  (φ e.1,e.2)

theorem ParentTiling.moves (h : ParentTiling N M T N' M' T') : MovesEdges h.vertex :=
  fun x i => by rw [h.vertex_add,h.vertex_step]

theorem moves_add (z : Vert N M T) : MovesEdges (fun x => x+z) :=
  fun x i => add_right_comm x (step i) z

namespace MovesEdges
variable (h : MovesEdges φ) (U x i)
include h

theorem shifted (a : ℤ) : φ (shiftAt x i a) = shiftAt (φ x) i a := by
  have u {n m l : ℕ} (y : Vert n m l) (b : ℤ) :
      shiftAt y i (b+1) = shiftAt y i b + step i := by rw [← shift_one,shift_sum]
  induction a using Int.induction_on with
  | zero => simp only [shift_zero]
  | succ b ih => rw [u,h,ih,u]
  | pred b ih =>
    apply add_right_cancel (b := step i)
    rw [← h,← u,← u,sub_add_cancel,ih]

theorem directed (r : ℕ) :
    segment (U ∘ mapLinks φ) x i r = segment U (φ x) i r := by
  induction r generalizing x with
  | zero => rfl
  | succ r ih => rw [segment,segment,ih,h]; rfl

theorem word (a : ℤ) : walk (U ∘ mapLinks φ) x i a = walk U (φ x) i a := by
  cases a with
  | ofNat r => exact h.directed U x i r
  | negSucc r => rw [walk,walk,h.directed,h.shifted]

theorem tree (z : Fin 3 → ℤ) :
    ordered x z (U ∘ mapLinks φ) = ordered (φ x) z U := by
  simp only [ordered,connector,offsetAt,h.word,h.shifted]

theorem angle (z : Fin 3 → ℤ) :
    chi x z i (U ∘ mapLinks φ) = chi (φ x) z i U := by
  simp only [chi,loop,h.tree,Function.comp_apply,mapLinks,arrive,offsetAt,h.shifted]

end MovesEdges

end KSVacuum.Haar.Forest.Rect.Mesh
