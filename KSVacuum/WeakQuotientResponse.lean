import KSVacuum.WeakQuotientMatching
import KSVacuum.WeakMaxwellSkew

/-!
# Exact six-link response of the physical twisted readout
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

private theorem embed_avg {D : Type} [Fintype D] (f : D → Circle.Color) :
    avg (fun i => Atlas.embed (f i)) = Atlas.embed (fun c => avg (fun i => f i c)) := by
  have q : (fun c => avg (fun i => f i c)) = avg f := by
    funext c
    simp only [avg,Pi.smul_apply,Finset.sum_apply]
  rw [q,avg,avg,map_smul,map_sum]

theorem response_at (clock : ∀ i : ℤ, P.time.axis.t i = i*d) (j : Fin 6) :
    let A := h.basisStar τ R (Clock.frames P Ω) v
    let B := (output (Clock.frames P Ω)).symm (readCircle P Ω A)
    (fun c => B (s,c) j) = (fun c => response (d:ℝ)⁻¹ (v (s,c)) j) := by
  let A := h.basisStar τ R (Clock.frames P Ω) v
  let t := Rect.TreeChart.root s.val
  have b := Clock.on_star P Ω (fromCircle A) t s
    (h.supported τ R (Clock.frames P Ω) v) (Rect.TreeChart.root_projects _) (Rect.ports j)
  rw [← fromCircle_read,parent_frame] at b
  have u (z : Sample d) :
      Clock.liftValue Ω (fromCircle A) (blockOrigin P t).1 (P.anchor s.val)
        (Rect.selectedPort (Rect.ports j) (KSVacuum.shift z.1) (KSVacuum.shift z.2)) =
        Atlas.embed (fun c => v (s,c) (Rect.chosen (Rect.ports j) z)) := by
    have q := h.child_frame τ R Ω v s clock (Rect.chosen (Rect.ports j) z)
    rw [Rect.chosen,Equiv.apply_symm_apply] at q
    exact q
  simp_rw [u] at b
  rw [embed_avg] at b
  apply Rect.Mesh.embed_injective
  refine b.trans (congrArg Atlas.embed ?_)
  funext c
  rw [Rect.chosen_response _ (NeZero.pos d),Equiv.symm_apply_apply]

theorem pure_response (clock : ∀ i : ℤ, P.time.axis.t i = i*d) :
    readCircle P Ω (h.basisStar τ R (Clock.frames P Ω) v) =
      output (Clock.frames P Ω) (batch P.Star (d:ℝ)⁻¹ v) := by
  apply (output (Clock.frames P Ω)).symm.injective
  rw [MeasurableEquiv.symm_apply_apply]
  funext p j
  exact congrFun (h.response_at τ R Ω v p.1 clock j) p.2

end Aligned

end KSVacuum.QuotientVolume.Torus
