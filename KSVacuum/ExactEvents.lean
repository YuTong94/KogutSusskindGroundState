import KSVacuum.MicroRing
import KSVacuum.MeasuredComparison

/-!
# Measurability of exact blocking, including the fallback at zero
-/

noncomputable section
open MeasureTheory Real
open scoped Quaternion KSVacuum.Haar
namespace KSVacuum.Weak.RandomLinks

variable {Ω : Type*} [MeasurableSpace Ω] {A : Ω → Links} {N M L : ℕ}

theorem adj {q : Ω → ℍ} (hq : Measurable q) :
    Measurable fun ω => star (q ω) :=
  (continuous_star : Continuous (star : ℍ → ℍ)).measurable.comp hq

theorem exact_step (ha : RandomLinks A) (s : Grid N M) :
    RandomLinks fun ω => s.block Profile.exactRule (A ω) := by
  intro v i
  have h : Measurable fun ω => s.mean (A ω) v i := by
    have e : Measurable fun ω => ∑ t : KSVacuum.Sample s.pitch,
        detour (A ω) (s.anchor v) i (s.span v i) (offset t) := by
      apply Finset.measurable_fun_sum
      intro t _
      exact ((ha.connect _ _).mul (ha.straight _ _ _)).mul (adj (ha.connect _ _))
    exact e.const_smul (Fintype.card (KSVacuum.Sample s.pitch) : ℝ)⁻¹
  exact Measurable.ite (measurableSet_eq_fun h.norm measurable_const)
    (ha.straight _ _ _) (h.norm.inv.smul h)

theorem exact_at (ha : RandomLinks A) (r : Plan N M) (k : ℕ) :
    RandomLinks fun ω => r.atSize (A ω) k := by
  induction r generalizing A with
  | done => exact ha
  | @step n _ _ s r ih =>
    by_cases h : k = n
    · simp only [Plan.atSize,ite_eq_left h]
      exact ha
    simp only [Plan.atSize,ite_eq_right h]
    exact ih (ha.exact_step s)

theorem all_tests (ha : RandomLinks A) (r : Plan N M) (L : ℕ) (x : ℝ) :
    MeasurableSet {ω | Tested r L x (A ω)} := by
  unfold Tested
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun _ => (ha.exact_at r k).test _

theorem site_test (ha : RandomLinks A) (r : Plan N M) (a : ℕ → ℝ) (k : ℕ) (v : Sites k) :
    MeasurableSet (Weak.test r a A k v) := by
  have b := ha.exact_at r k
  have h : Measurable fun ω => plaquette (r.atSize (A ω) k) (liftSite v) :=
    ((b _ _).mul (b _ _)).mul (adj ((b _ _).mul (b _ _)))
  exact measurableSet_lt measurable_const
    (cont_round.measurable.comp h)

end KSVacuum.Weak.RandomLinks
