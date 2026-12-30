import KSVacuum.WeakQuotientExtract

/-!
# Subtract the piecewise constant reference without changing volume
-/

noncomputable section
open Finset Real MeasureTheory Filter Topology
open scoped Classical
namespace KSVacuum.QuotientVolume.Interval

open Haar KSVacuum.QuotientVolume.Circle
variable {N M S d : ℕ} {hn : 0 < N} {hm : 0 < M}

namespace Anchors

variable (a : Anchors hn hm)

def cell (v : Sites N) := a.embed (a.project v)

theorem cell_fix (v : Sites N) (h : v ∈ a.sites) : a.cell v = v := by
  obtain ⟨w,_,rfl⟩ := mem_image.mp h
  exact congrArg a.embed (a.left w)

theorem cell_root : a.cell (root hn) = root hn := a.cell_fix _ a.has_root

/-- All of the retained time sum goes on the last fine step. -/
def extension (hd : 0 < d) (x : RetainedValue M) : P N d :=
  fun s =>
    if s.2.1 = root hn then
      if s.1 = (⟨d-1,by omega⟩ : Fin d) then x (root hm,s.2.2) else 0
    else if a.project s.2.1 = root hm then 0 else x (a.project s.2.1,s.2.2)

theorem extension_meas (hd : 0 < d) : Measurable (a.extension hd) := by
  apply Measurable.of_eval
  intro s
  unfold extension
  split
  · split
    exacts [measurable_pi_apply _,measurable_const]
  split
  exacts [measurable_const,measurable_pi_apply _]

theorem extension_extract (hd : 0 < d) (u : P N d) :
    a.extension hd (a.extract hd u) = reference hn hd a.cell u := by
  funext s
  unfold extension reference
  rw [a.extract_root]
  have q : a.cell s.2.1 = root hn ↔ a.project s.2.1 = root hm := a.root_iff _
  unfold relative
  by_cases h : a.project s.2.1 = root hm
  · rw [ite_eq_left h,ite_eq_left (q.mpr h)]
    rfl
  rw [ite_eq_right h,ite_eq_right (mt q.mp h),a.extract_other hd u _ h]
  rfl

def extra (hd : 0 < d) (x : RetainedValue M) := vertex hn a.sites (a.extension hd x)

theorem extra_meas (hd : 0 < d) : Measurable (a.extra hd) :=
  (law hn a.sites d).measurable.snd.comp (a.extension_meas hd)

def separate (hd : 0 < d) :
    P N d ≃ᵐ RetainedValue M × (a.InternalSlot d → ℝ) :=
  (a.raw hd).trans (Weak.Gaussian.center _ (a.extra_meas hd))

theorem separate_law (hd : 0 < d) :
    MeasurePreserving (a.separate hd) volume (volume.prod volume) :=
  (Weak.Gaussian.center_law _ (a.extra_meas hd)).comp (a.raw_law hd)

theorem separate_apply (hd : 0 < d) (u : P N d) :
    a.separate hd u =
      (a.extract hd u,vertex hn a.sites (u - reference hn hd a.cell u)) := by
  change (a.extract hd u,vertex hn a.sites u - vertex hn a.sites (a.extension hd (a.extract hd u))) = _
  rw [a.extension_extract]
  congr 1
  funext s
  simp only [vertex,map_sub,Pi.sub_apply]

end Anchors

end KSVacuum.QuotientVolume.Interval
