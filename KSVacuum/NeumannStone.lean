import KSVacuum.NeumannAlgebra
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Uniform approximation on a rectangular box by admissible Neumann modes
-/

noncomputable section
open MeasureTheory Set Finset Real
namespace KSVacuum.Neumann

variable {I : Type} [DecidableEq I] [Fintype I]

namespace Box
variable (B : Box I)

def algebra : Subalgebra ℝ C(B.carrier, ℝ) where
  carrier := {f | ∃ g ∈ B.waves, g.restrict B.carrier = f}
  mul_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f*g, B.waves_mul hf hg, rfl⟩
  add_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f+g, B.waves.add_mem hf hg, rfl⟩
  zero_mem' := ⟨0, B.waves.zero_mem, rfl⟩
  one_mem' := ⟨1, B.one_mem, rfl⟩
  algebraMap_mem' a := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact ⟨a • 1, B.waves.smul_mem _ B.one_mem, rfl⟩

theorem separates : B.algebra.SeparatesPoints := by
  intro x y h
  obtain ⟨i, hi⟩ := Function.ne_iff.mp (show x.val ≠ y.val from fun e => h (Subtype.ext e))
  let a := π / (B.hi i - B.lo i)
  have hp := sub_pos.mpr (B.lt i)
  have ha : 0 < a := div_pos pi_pos hp
  have hu : a * (B.hi i - B.lo i) = π := div_mul_cancel₀ _ hp.ne'
  have hm : B.factor i a ∈ B.waves := by
    simpa only [mul_one] using B.factor_mul i a (by rw [hu, sin_pi]) B.one_mem
  let f := (B.factor i a).restrict B.carrier
  refine ⟨f, ⟨f, ⟨B.factor i a, hm, rfl⟩, rfl⟩, ?_⟩
  have l (z : B.carrier) : a * (z.val i - B.lo i) ∈ Icc 0 π := by
    exact ⟨mul_nonneg ha.le (sub_nonneg.mpr (z.property.1 i)),
      (mul_le_mul_of_nonneg_left (sub_le_sub (z.property.2 i) (le_refl (B.lo i))) ha.le).trans_eq hu⟩
  intro e
  exact hi (sub_left_inj.mp (mul_left_cancel₀ ha.ne' (injOn_cos (l x) (l y) e)))

theorem uniform (f : Fn I) {ε : ℝ} (hε : 0 < ε) :
    ∃ g ∈ B.waves, ∀ x ∈ B.carrier, |f x - g x| < ε := by
  let : CompactSpace B.carrier := isCompact_iff_compactSpace.mp isCompact_Icc
  have hd : Dense (B.algebra : Set C(B.carrier, ℝ)) := by
    rw [dense_iff_closure_eq]
    change (B.algebra.topologicalClosure : Set C(B.carrier, ℝ)) = _
    rw [ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints _ B.separates]
    rfl
  obtain ⟨_, ⟨g, hg, rfl⟩, e⟩ := Metric.mem_closure_iff.mp (hd (f.restrict B.carrier)) ε hε
  refine ⟨g, hg, fun x hx => ?_⟩
  rw [← Real.dist_eq]
  exact lt_of_le_of_lt (ContinuousMap.dist_apply_le_dist (f := f.restrict B.carrier)
    (g := g.restrict B.carrier) ⟨x, hx⟩) e

theorem waves_range (P : Potential I) {f : Fn I} (hf : f ∈ B.waves) :
    ∃ (v : Test B) (a : ℝ), v.D (P.scaled 0) + a • (1 : Fn I) = f := by
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨w, hw, rfl⟩ := hg
    exact represent P hw
  | zero => exact ⟨Test.zero B, 0, by simp [Test.D_zero]⟩
  | add g k _ _ hg hk =>
    obtain ⟨v, a, rfl⟩ := hg
    obtain ⟨u, b, rfl⟩ := hk
    exact ⟨v.plus u, a+b, by rw [Test.D_plus, add_smul]; abel⟩
  | smul a g _ hg =>
    obtain ⟨v, b, rfl⟩ := hg
    exact ⟨v.scale a, a*b, by rw [Test.D_scale, smul_add, smul_smul]⟩

end Box

end KSVacuum.Neumann
