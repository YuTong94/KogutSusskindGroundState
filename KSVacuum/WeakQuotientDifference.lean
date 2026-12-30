import KSVacuum.WeakQuotientTips

/-!
# Incidence on every forest link is a difference without a seam rotation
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
variable (h : Aligned P) (τ : Fin S → Fin S) (R : Circle.Twist S)

theorem gradient_row (y : h.anchors.Lost S d → ℝ)
    (j : Fin S) (i : Fin d) (s : Haar.Edge N ⊕ Sites N) (c : Fin 3) :
    h.anchors.gradient (NeZero.pos d) τ R y (finProdFinEquiv (j,i),s,c) =
      grad (NeZero.pos N) (fun _ => NeZero.pos d) τ R (h.anchors.values y) j i s c := by
  unfold Anchors.gradient
  simp
  rw [Equiv.symm_apply_apply]

theorem difference (y : h.anchors.Lost S d → ℝ) (e : Rect.Edge N N (S*d)) (c : Fin 3)
    (q : e.2 = 2 → P.time.coord e.1.2.2 + 1 < d) :
    h.anchors.gradient (NeZero.pos d) τ R y (rowIndex N (S*d) (e,c)) =
      h.field y (Rect.tip e) c - h.field y e.1 c := by
  obtain ⟨x,k⟩ := e
  obtain ⟨⟨⟨j,i⟩,v⟩,rfl⟩ := (origin N S d).surjective x
  have u : k = direction .x ∨ k = direction .y ∨ k = 2 := by fin_cases k <;> decide
  rcases u with rfl | rfl | rfl
  · rw [spatial_row j i v c .x,spatial_tip j i v .x,h.at_origin,h.at_origin,h.gradient_row]
    rfl
  · rw [spatial_row j i v c .y,spatial_tip j i v .y,h.at_origin,h.at_origin,h.gradient_row]
    rfl
  have p := q rfl
  rw [position_time,(h.time j i).2] at p
  rw [temporal_row,temporal_tip j i v p,h.at_origin,h.at_origin,h.gradient_row]
  simp only [grad,dite_eq_left p,Pi.sub_apply]

include h in
theorem no_seam (x : P.Internal) :
    (P.link x.val).2 = 2 → P.time.coord (P.link x.val).1.2.2 + 1 < d := by
  have t : P.time.coord x.val.2.2 < d := by
    obtain ⟨⟨j,i⟩,e⟩ := (blockTime S d).surjective x.val.2.2
    rw [← e]
    exact (h.time j i).2.trans_lt i.isLt
  have p := mt (P.height_zero x.val).mpr x.property
  unfold Rect.Mesh.rooted at p
  unfold Rect.Mesh.link Rect.Mesh.parent
  cases e : P.blackCell x.val
  · simp only [Bool.false_eq_true,↓reduceIte]
    intro b
    have u := b
    unfold Rect.Mesh.backDir at u
    split at u
    · contradiction
    split at u
    · contradiction
    rw [b]
    have r := (P.time.back x.val.2.2 (by omega)).2
    change P.time.coord (x.val.2.2-1) + 1 < d
    omega
  simp

end Aligned

end KSVacuum.QuotientVolume.Torus
