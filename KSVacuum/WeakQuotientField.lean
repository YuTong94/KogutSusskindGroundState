import KSVacuum.WeakQuotientInterior

/-!
# Evaluation of a lost-variable field on internal vertices and anchors
-/

noncomputable section
open Finset Real MeasureTheory Filter Topology
open scoped Classical
namespace KSVacuum.QuotientVolume.Torus

open Haar Haar.Forest Physical.PW.Micro KSVacuum.QuotientVolume.Interval
open Fin.CommRing
variable {N M S d : ℕ} [NeZero N] [NeZero M] [NeZero S] [NeZero d]
    {P : Rect.Mesh d N N (S*d) M M S}

namespace Aligned
variable (h : Aligned P)

def field (y : h.anchors.Lost S d → ℝ) (x : Rect.Vert N N (S*d)) :=
  let w := (origin N S d).symm x
  h.anchors.values y w.1.1 w.1.2 w.2

theorem at_origin (y : h.anchors.Lost S d → ℝ) (j : Fin S) (i : Fin d) (v : Sites N) :
    h.field y (origin N S d ((j,i),v)) = h.anchors.values y j i v := by
  unfold field
  rw [Equiv.symm_apply_apply]

theorem field_root (y : h.anchors.Lost S d → ℝ) (x : Rect.Vert N N (S*d))
    (q : P.height x = 0) : h.field y x = 0 := by
  obtain ⟨⟨⟨j,i⟩,v⟩,rfl⟩ := (origin N S d).surjective x
  obtain ⟨p,b⟩ := (h.origin_rooted j i v).mp ((P.height_zero _).mp q)
  obtain ⟨w,_,rfl⟩ := mem_image.mp b
  rw [h.at_origin,show i = ⟨0,NeZero.pos d⟩ from Fin.ext p]
  exact h.anchors.values_zero y j _ w

theorem field_node (y : h.anchors.Lost S d → ℝ) (z : h.anchors.Lost S d) :
    h.field y (h.nodes z).1.val (h.nodes z).2 = y z := by
  change h.field y (coordinate N S d (z.1,z.2.val)).1
    (coordinate N S d (z.1,z.2.val)).2 = _
  obtain ⟨j,⟨⟨i,v,c⟩,q⟩⟩ := z
  simp only [coordinate_apply,h.at_origin]
  by_cases e : v = root (NeZero.pos N)
  · subst v
    simp only [kept,↓reduceIte] at q
    have t : (finRotate d i).val = i.val+1 := by rw [turn_value,ite_eq_right q]
    simp only [↓reduceIte,Anchors.values,t,Nat.succ_pos]
    congr 1
  simp only [e,↓reduceIte,Anchors.values,dite_eq_right q]

end Aligned

end KSVacuum.QuotientVolume.Torus
