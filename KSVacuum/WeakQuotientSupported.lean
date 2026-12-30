import KSVacuum.WeakQuotientKernel
import KSVacuum.WeakQuotientClear

/-!
# The pure six-link basis vanishes off the reserved stars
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
open KSVacuum.QuotientVolume.Star
variable (h : Aligned P) (τ : Fin S → Fin S) (R : Circle.Twist S) (q : Frames P.Star)
    {K : Type} [Fintype K] (label : K ≃ FreeSlots P)
    {read : Circle.Data N (S*d) → Circle.Data M S} (m : Measurable read)

open Rect.TreeChart.Twisted

theorem basis_value (v : Batch P.Star) (s : P.Star) (c : Fin 3) (j : Fin 6) :
    h.basisStar τ R q v (rowIndex N (S*d) (P.childEdge (s,Rect.ports j),c)) =
      q.change.symm v (s,c) j := by
  rw [← h.star_index]
  exact congrFun (congrFun (congrArg Prod.fst (congrArg Prod.snd (h.basis_rows τ R q v)))
    (s,c)) j

theorem supported_row (v : Batch P.Star) (e : Rect.Edge N N (S*d)) (c : Fin 3)
    (r : ¬ P.reserved e) : h.basisStar τ R q v (rowIndex N (S*d) (e,c)) = 0 := by
  obtain ⟨z,t⟩ := h.indices.surjective (rowIndex N (S*d) (e,c))
  rw [← t]
  have b := h.basis_rows τ R q v
  rcases z with x | ⟨⟨s,i⟩,j⟩ | y
  · exact congrFun (congrArg Prod.fst b) x
  · rw [h.star_index] at t
    have u := congrArg Prod.fst ((rowIndex _ _).injective t)
    change P.childEdge (s,Rect.ports j) = e at u
    exact (r (u ▸ P.reserved_child (s,Rect.ports j))).elim
  exact congrFun (congrArg Prod.snd (congrArg Prod.snd b)) y

theorem supported (v : Batch P.Star) :
    Clock.ReservedOnly P (fromCircle (h.basisStar τ R q v)) := by
  intro e r
  change Atlas.embed (fun c => h.basisStar τ R q v (rowIndex N (S*d) (e,c))) = 0
  rw [show (fun c => h.basisStar τ R q v (rowIndex N (S*d) (e,c))) = 0 from
    funext (fun c => h.supported_row τ R q v e c r),map_zero]

end Aligned

end KSVacuum.QuotientVolume.Torus
