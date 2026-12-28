import KSVacuum.SpatialControl

/-!
# Measurability of the first-failure events

Only the individual quaternion coordinates of the random links need
to be Borel measurable. Curvature uses a countable intersection on
the periodic cover.
-/

noncomputable section
open MeasureTheory
open scoped Quaternion
namespace KSVacuum.Weak

local instance : MeasurableSpace ℍ := borel _
local instance : BorelSpace ℍ := ⟨rfl⟩

variable {N M : ℕ} {Ω : Type*} [MeasurableSpace Ω] {A : Ω → Links}

def RandomLinks (A : Ω → Links) : Prop := ∀ v i, Measurable fun ω => A ω v i

namespace RandomLinks

private theorem adjoint {q : Ω → ℍ} (hq : Measurable q) :
    Measurable (fun ω => star (q ω)) :=
  (continuous_star : Continuous (star : ℍ → ℍ)).measurable.comp hq

theorem path (ha : RandomLinks A) (v : Site) (i : Axis) (n : ℕ) :
    Measurable fun ω => segment (A ω) v i n := by
  induction n with
  | zero => exact measurable_const
  | succ n ih => exact ih.mul (ha _ _)

theorem straight (ha : RandomLinks A) (v : Site) (i : Axis) (a : ℤ) :
    Measurable fun ω => line (A ω) v i a := by
  by_cases h : 0 ≤ a
  · simp only [line,h,↓reduceIte]
    exact ha.path _ _ _
  · simp only [line,h,↓reduceIte]
    exact adjoint (ha.path _ _ _)

theorem connect (ha : RandomLinks A) (v s : Site) :
    Measurable fun ω => connector (A ω) v s :=
  (ha.straight _ _ _).mul (ha.straight _ _ _)

theorem block (ha : RandomLinks A) (s : Grid N M) :
    RandomLinks fun ω => s.block Smoothing.profile (A ω) := by
  intro v i
  have h : Measurable fun ω => s.mean (A ω) v i := by
    have e : Measurable fun ω => ∑ t : Sample s.pitch,
        detour (A ω) (s.anchor v) i (s.span v i) (offset t) := by
      apply Finset.measurable_fun_sum
      intro t _
      exact ((ha.connect _ _).mul (ha.straight _ _ _)).mul (adjoint (ha.connect _ _))
    exact e.const_smul (Fintype.card (Sample s.pitch) : ℝ)⁻¹
  simp only [Grid.block,Smoothing.normalize_eq]
  exact (Smoothing.radial_contDiff.continuous.measurable.comp h).inv.smul h

theorem test (ha : RandomLinks A) (d : ℝ) :
    MeasurableSet {ω | Curvature (A ω) d} := by
  unfold Curvature
  rw [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro v
  have h : Measurable fun ω => plaquette (A ω) v :=
    ((ha _ _).mul (ha _ _)).mul (adjoint ((ha _ _).mul (ha _ _)))
  exact measurableSet_le (h.sub_const 1).norm measurable_const

theorem event (ha : RandomLinks A) (r : Plan N M) (δ : ℕ → ℝ) (k : ℕ) :
    MeasurableSet (r.event A δ k) := by
  induction r generalizing A with
  | done => exact MeasurableSet.empty
  | @step N K M s t ih =>
    have hp : MeasurableSet {ω | Curvature (A ω) (δ t.depth) ∧ s.Regular (δ t.depth)} :=
      (ha.test _).inter (MeasurableSet.const _)
    exact ((MeasurableSet.const (N = k)).inter hp.compl).union
      (hp.inter (ih (ha.block s)))

end RandomLinks
end KSVacuum.Weak
