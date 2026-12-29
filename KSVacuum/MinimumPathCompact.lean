import KSVacuum.HessianChartEquivariant
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Continuity of the selected minimizing path on a common compact domain
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.MinimumPath

variable {E : Type} [TopologicalSpace E] {S : Set E} {x : ℝ → E}
  {A B : E → ℝ} {t : ℝ}
open Set

def value (A B : E → ℝ) (x : ℝ → E) (s : ℝ) := A (x s) + s * B (x s)

structure Path (S : Set E) (A B : E → ℝ) (x : ℝ → E) : Prop where
  compact : IsCompact S
  base : ContinuousOn A S
  perturbation : ContinuousOn B S
  mem : ∀ t ∈ Icc (0:ℝ) 1, x t ∈ S
  least : ∀ t ∈ Icc (0:ℝ) 1, ∀ y ∈ S, value A B x t ≤ A y + t * B y
  rigid : ∀ t ∈ Icc (0:ℝ) 1, ∀ y ∈ S, A y + t * B y ≤ value A B x t → y = x t

namespace Path
variable (h : Path S A B x)
include h

theorem continuous : ContinuousOn x (Icc (0:ℝ) 1) := by
  let T := Icc (0:ℝ) 1
  let u : T → S := fun t => ⟨x t, h.mem t t.prop⟩
  let W : T × S → ℝ := fun p => A p.2 + (p.1:ℝ) * B p.2
  have a : Continuous W :=
    (h.base.domRestrict.comp continuous_snd).add
      ((continuous_subtypeVal.comp continuous_fst).mul
        (h.perturbation.domRestrict.comp continuous_snd))
  have d : u.graph = ⋂ y : S, {p : T × S | W p ≤ W (p.1,y)} := by
    ext ⟨t,z⟩
    simp only [mem_iInter,mem_ofPred_eq]
    constructor
    · intro hz
      have e : z = u t := by simpa [eq_comm] using hz
      subst z
      exact fun y => h.least t t.prop y y.prop
    intro hz
    have e : z = u t := Subtype.ext (h.rigid t t.prop z z.prop (hz (u t)))
    subst z
    simp
  let _ : CompactSpace S := isCompact_iff_compactSpace.mp h.compact
  have v : Continuous u := continuous_of_isClosed_graph (d.symm ▸
    isClosed_iInter fun y => isClosed_le a (a.comp (continuous_fst.prodMk continuous_const)))
  exact continuousOn_iff_continuous_domRestrict.mpr (continuous_subtypeVal.comp v)

theorem continuous_value : ContinuousOn (value A B x) (Icc (0:ℝ) 1) :=
  (h.base.comp h.continuous h.mem).add
    (continuousOn_id.mul (h.perturbation.comp h.continuous h.mem))

end Path

end KSVacuum.MinimumPath
