import KSVacuum.CoverKernelSpanTimeMove
import KSVacuum.VarianceRootDeckTransport

/-!
# Commutation of the physical word with compatible translations
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas TreeChart TreeChart.Series Linearized
open Uneven
open Uneven.Slab.Elliptic.Exhaustion hiding origin project
open Energy.Flow
open scoped Quaternion
variable {k n m l N M T : ℕ} {P : Mesh k N M T n m l}
  {u z : Energy.Lattice}

def movedEdge (N M T : ℕ) (z : Energy.Lattice) : Edge N M T → Edge N M T :=
  mapLinks (fun x => x + project N M T z)

theorem addProject (N M T : ℕ) (x z : Energy.Lattice) :
    project N M T (x+z) = project N M T x + project N M T z := by
  simp [project]

theorem movedEdge_cancel (z : Energy.Lattice) (e : Edge N M T) :
    movedEdge N M T (-z) (movedEdge N M T z e) = e := by
  have h : project N M T (-z) = -project N M T z := by simp [project]
  simp [movedEdge,mapLinks,h]

theorem movedEdge_surj (N M T : ℕ) (z : Energy.Lattice) :
    Function.Surjective (movedEdge N M T z) :=
  fun e => ⟨movedEdge N M T (-z) e,by simpa only [neg_neg] using movedEdge_cancel (-z) e⟩

private theorem moved_base [NeZero n] {a : Partition k N n} {p q : ℤ}
    (h : ∀ x, a.axis.t (x+p) = a.axis.t x + q) (i : ZMod n) :
    a.base (i+p) = a.base i + (q:ZMod N) := by
  obtain ⟨j,rfl⟩ : ∃ j : ℤ, (j:ZMod n) = i := ⟨i.val,by simp⟩
  rw [←Int.cast_add,a.base_cast,a.base_cast,h,Int.cast_add]

private theorem moved_length [NeZero n] {a : Partition k N n} {p q : ℤ}
    (h : ∀ x, a.axis.t (x+p) = a.axis.t x + q) (i : ZMod n) :
    a.length (i+p) = a.length i := by
  obtain ⟨j,rfl⟩ : ∃ j : ℤ, (j:ZMod n) = i := ⟨i.val,by simp⟩
  rw [←Int.cast_add,a.length_cast,a.length_cast,add_right_comm j p,h,h,add_sub_add_right_eq_sub]

variable [NeZero n] [NeZero m] [NeZero l]
  (a : TimeMove P u z)

include a
theorem TimeMove.anchor (v : Vert n m l) :
    P.anchor (v + project n m l u) = P.anchor v + project N M T z :=
  Prod.ext (moved_base a.east v.1)
    (Prod.ext (moved_base a.north v.2.1) (moved_base a.time v.2.2))

theorem TimeMove.span (v : Vert n m l) (i : Fin 3) :
    P.span (v + project n m l u) i = P.span v i := by
  fin_cases i
  · exact moved_length a.east v.1
  · exact moved_length a.north v.2.1
  · exact moved_length a.time v.2.2

theorem TimeMove.word (U : Edge N M T → GroupQ) (v : Vert n m l) (i : Fin 3) (b c : ℤ) :
    P.word (U ∘ movedEdge N M T z) b c v (i,false) =
      P.word U b c (v + project n m l u) (i,false) := by
  let φ : Vert N M T → Vert N M T := fun x => x + project N M T z
  have h : MovesEdges φ := moves_add _
  change P.word (U ∘ mapLinks φ) _ _ _ _ = _
  have e : φ (P.anchor v) = P.anchor (v + project n m l u) := (a.anchor v).symm
  simp only [Mesh.word,Mesh.travel,Bool.false_eq_true,ite_false,detour,connector,offsetAt,
    h.word,h.shifted,e,a.span]

theorem TimeMove.block (U : Edge N M T → GroupQ) :
    P.block (U ∘ movedEdge N M T z) = P.block U ∘ movedEdge n m l u := by
  funext e
  change P.blockOut (U ∘ movedEdge N M T z) e.1 (e.2,false) =
    P.blockOut U (e.1 + project n m l u) (e.2,false)
  simp only [blockOut,raw,a.word]

end KSVacuum.Haar.Forest.Rect.Mesh
