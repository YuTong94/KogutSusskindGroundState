import KSVacuum.WeakQuotientTime
import KSVacuum.WeakQuotientReference

/-!
# Volume of the lost parameters on the whole time circle
-/

noncomputable section
open Finset Real MeasureTheory Filter Topology
open scoped Classical
namespace KSVacuum.QuotientVolume.Interval

open Haar KSVacuum.QuotientVolume.Circle
variable {N M S d : ℕ} {hn : 0 < N} {hm : 0 < M}

namespace Anchors

variable (a : Anchors hn hm)
abbrev Lost (a : Anchors hn hm) (S d : ℕ) := Fin S × a.InternalSlot d

/-- Parallel transfer of the retained anchor values and the internal
gradient potentials, including the final interval at the seam. -/
def factor (S : ℕ) (hd : 0 < d) :
    P N (S*d) ≃ᵐ (a.Lost S d → ℝ) × P M S :=
  ((group N S d).trans (bundle S (a.separate hd))).trans
    (((MeasurableEquiv.curry (Fin S) (Sites M × Fin 3) ℝ).symm.prodCongr
       (MeasurableEquiv.curry (Fin S) (a.InternalSlot d) ℝ).symm).trans
       MeasurableEquiv.prodComm)

theorem factor_law (S : ℕ) (hd : 0 < d) :
    MeasurePreserving (a.factor S hd) volume (volume.prod volume) := by
  have p := (bundle_law S (a.separate_law hd)).comp (group_law N S d)
  have q := (Weak.Gaussian.curry_volume (Fin S) (Sites M × Fin 3) ℝ).symm
    (MeasurableEquiv.curry _ _ _)
  have r := (Weak.Gaussian.curry_volume (Fin S) (a.InternalSlot d) ℝ).symm
    (MeasurableEquiv.curry _ _ _)
  exact Measure.measurePreserving_swap.comp ((q.prod r).comp p)

theorem factor_retained (hd : 0 < d) (u : P N (S*d)) (j : Fin S)
    (v : Sites M) (c : Fin 3) :
    (a.factor S hd u).2 (j,v,c) = a.extract hd (group N S d u j) (v,c) := rfl

theorem factor_root (hd : 0 < d) (u : P N (S*d)) (j : Fin S) (c : Fin 3) :
    (a.factor S hd u).2 (j,root hm,c) =
      ∑ i : Fin d, u (finProdFinEquiv (j,i),root hn,c) :=
  a.extract_root hd (group N S d u j) c

theorem factor_based (hd : 0 < d) (u : P N (S*d)) (j : Fin S) (v : Sites M) :
    potential hm (a.factor S hd u).2 j v =
      potential hn u (finProdFinEquiv (j,⟨0,hd⟩)) (a.embed v) := by
  by_cases h : v = root hm
  · simp [potential,h,a.based]
  funext c
  unfold potential
  rw [ite_eq_right h,ite_eq_right (mt (a.root_iff _).mp h)]
  exact a.extract_other hd (group N S d u j) v h c

def rest (hd : 0 < d) (u : P N (S*d)) (j : Fin S) :=
  let x := group N S d u j
  x - reference hn hd a.cell x

theorem rest_zero (hd : 0 < d) (u : P N (S*d)) (j : Fin S) :
    coarse hn a.sites (a.rest hd u j) = 0 :=
  remainder hn hd a.sites a.cell a.cell_fix _

theorem factor_internal (hd : 0 < d) (u : P N (S*d)) (j : Fin S)
    (s : a.InternalSlot d) :
    (a.factor S hd u).1 (j,s) = vertex hn a.sites (a.rest hd u j) s := by
  change (a.separate hd (group N S d u j)).2 s = _
  rw [a.separate_apply]
  rfl

end Anchors

end KSVacuum.QuotientVolume.Interval
