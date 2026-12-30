import KSVacuum.WeakQuotientEdges
import KSVacuum.WeakQuotientField

/-!
# Single-link endpoint formulae in the aligned time frame
-/

noncomputable section
open Finset Real MeasureTheory Filter Topology
open scoped Classical
namespace KSVacuum.QuotientVolume.Torus

open Haar Haar.Forest Physical.PW.Micro KSVacuum.QuotientVolume.Interval
open Fin.CommRing
variable {N M S d : ℕ} [NeZero N] [NeZero M] [NeZero S] [NeZero d]
    {P : Rect.Mesh d N N (S*d) M M S}

abbrev direction (i : Axis) : Fin 3 := match i with
  | .x => 0
  | .y => 1

variable (j : Fin S) (i : Fin d) (v : Sites N) (c : Fin 3)

theorem spatial_row (k : Axis) :
    rowIndex N (S*d) ((origin N S d ((j,i),v),direction k),c) =
      (finProdFinEquiv (j,i),.inl (v,k),c) := by
  change ((ZMod.finEquiv (S*d)).symm (ZMod.finEquiv (S*d) (finProdFinEquiv (j,i))),
    (match Rect.directions (direction k) with
      | some l => Sum.inl (spatialSiteEquiv N ((spatialSiteEquiv N).symm v),l)
      | none => Sum.inr (spatialSiteEquiv N ((spatialSiteEquiv N).symm v))),c) = _
  rw [RingEquiv.symm_apply_apply,Equiv.apply_symm_apply]
  cases k <;> rfl

theorem temporal_row :
    rowIndex N (S*d) ((origin N S d ((j,i),v),2),c) =
      (finProdFinEquiv (j,i),.inr v,c) := by
  change ((ZMod.finEquiv (S*d)).symm (ZMod.finEquiv (S*d) (finProdFinEquiv (j,i))),
    Sum.inr (spatialSiteEquiv N ((spatialSiteEquiv N).symm v)),c) = _
  rw [RingEquiv.symm_apply_apply,Equiv.apply_symm_apply]

theorem spatial_tip (k : Axis) :
    Rect.tip (origin N S d ((j,i),v),direction k) =
      origin N S d ((j,i),target (NeZero.pos N) (v,k)) := by
  obtain ⟨x,rfl⟩ := (spatialSiteEquiv N).surjective v
  rw [← spatial_target]
  cases k <;> simp [Rect.tip,Rect.step,direction,origin,spatialStep]

theorem clock_add (q : i.val+1 < d) :
    blockTime S d (j,i) + 1 = blockTime S d (j,⟨i.val+1,q⟩) := by
  change ZMod.finEquiv (S*d) _ + 1 = ZMod.finEquiv (S*d) _
  rw [fin_cast,fin_cast]
  change (((i.val+d*j.val : ℕ) : ZMod (S*d)) + 1) = ((i.val+1+d*j.val : ℕ) : ZMod (S*d))
  push_cast
  ring

theorem temporal_tip (q : i.val+1 < d) :
    Rect.tip (origin N S d ((j,i),v),2) =
      origin N S d ((j,⟨i.val+1,q⟩),v) := by
  simp [Rect.tip,Rect.step,origin,clock_add j i q]

end KSVacuum.QuotientVolume.Torus
