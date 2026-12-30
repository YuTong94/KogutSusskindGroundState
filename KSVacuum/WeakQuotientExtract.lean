import KSVacuum.WeakQuotientAnchors
import KSVacuum.WeakGaussianShear

/-!
# Exact anchor extraction on one interval
-/

noncomputable section
open Finset Real MeasureTheory Filter Topology
open scoped Classical
namespace KSVacuum.QuotientVolume.Interval

open Haar KSVacuum.QuotientVolume.Circle
variable {N M S d : ℕ} {hn : 0 < N} {hm : 0 < M}

namespace Anchors

variable (a : Anchors hn hm)

abbrev InternalSlot (a : Anchors hn hm) (d : ℕ) := Internal hn a.sites d
abbrev RetainedValue (M : ℕ) := Sites M × Fin 3 → ℝ

def extract (hd : 0 < d) (u : P N d) : RetainedValue M :=
  fun j => coarse hn a.sites u (a.keep hd j)

theorem extract_root (hd : 0 < d) (u : P N d) (c : Fin 3) :
    a.extract hd u (root hm,c) = ∑ i : Fin d, u (i,root hn,c) := by
  simp only [extract,coarse,keep,Equiv.coe_fn_mk,a.based,↓reduceIte]
  rw [root_out,show d-1+1 = d by omega,total]

theorem extract_other (hd : 0 < d) (u : P N d) (v : Sites M) (h : v ≠ root hm)
    (c : Fin 3) : a.extract hd u (v,c) = u (⟨0,hd⟩,a.embed v,c) := by
  have q := mt (a.root_iff v).mp h
  simp only [extract,coarse,keep,Equiv.coe_fn_mk,q,↓reduceIte]
  rw [other_out hn u _ _ q]
  simp [full,relative,q]

def unit (hn : 0 < N) (d : ℕ) : P N d ≃ᵐ P N d :=
  ((rearrange hn d).equivOfDetNeZero (by rw [unipotent]; norm_num)
    ).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv

def raw (hd : 0 < d) :
    P N d ≃ᵐ RetainedValue M × (a.InternalSlot d → ℝ) :=
  ((unit hn d).trans
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ => ℝ) (kept hn a.sites))).trans
      ((MeasurableEquiv.piCongrLeft (fun _ => ℝ) (a.keep hd)).symm.prodCongr (.refl _))

theorem raw_apply (hd : 0 < d) (u : P N d) :
    a.raw hd u = (a.extract hd u,vertex hn a.sites u) := rfl

theorem raw_law (hd : 0 < d) :
    MeasurePreserving (a.raw hd) volume (volume.prod volume) := by
  let e := a.keep hd
  have q := (volume_measurePreserving_piCongrLeft (fun _ => ℝ) e).symm
    (MeasurableEquiv.piCongrLeft (fun _ => ℝ) e)
  exact (q.prod (MeasurePreserving.id volume)).comp (law hn a.sites d)

end Anchors

end KSVacuum.QuotientVolume.Interval
