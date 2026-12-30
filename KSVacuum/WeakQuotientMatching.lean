import KSVacuum.WeakQuotientPhase
import KSVacuum.WeakQuotientSupported

/-!
# Matching the child and parent colour triples in the black-star frame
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
open Rect.TreeChart.Twisted
variable (h : Aligned P) (τ : Fin S → Fin S) (R : Circle.Twist S) (Ω : GroupQ)
    (v : Batch P.Star) (s : P.Star)

theorem child_frame (clock : ∀ i : ℤ, P.time.axis.t i = i*d) (j : Fin 6) :
    Clock.liftValue Ω (fromCircle (h.basisStar τ R (Clock.frames P Ω) v))
      (blockOrigin P (Rect.TreeChart.root s.val)).1 (P.anchor s.val) (Rect.ports j) =
      Atlas.embed (fun c => v (s,c) j) := by
  let q := Clock.frames P Ω
  let A := h.basisStar τ R q v
  have t : Clock.triple A (P.childEdge (s,Rect.ports j)) =
      fun c => q.change.symm v (s,c) j := funext (fun c => h.basis_value τ R q v s c j)
  rw [← Clock.embed_frame]
  change Atlas.embed (QuotientVolume.signed (Clock.phase (S*d) Ω
    (P.time.axis.t (Rect.TreeChart.root s.val).1) (Rect.ports j)) (Rect.ports j).2
    (Clock.triple A (P.childEdge (s,Rect.ports j)))) = _
  rw [clock,Clock.compatible _ _ _ _ _ (NeZero.pos d),t]
  apply congrArg Atlas.embed
  funext c
  exact congrFun (congrFun (q.change.apply_symm_apply v) (s,c)) j

omit [NeZero N] [NeZero d] in
theorem parent_frame (A : Circle.Data M S) (j : Fin 6) :
    Clock.liftValue Ω (fromCircle A) (Rect.TreeChart.root s.val).1 s.val (Rect.ports j) =
      Atlas.embed (fun c => (output (Clock.frames P Ω)).symm A (s,c) j) := by
  rw [← Clock.embed_frame]
  rfl

end Aligned

end KSVacuum.QuotientVolume.Torus
