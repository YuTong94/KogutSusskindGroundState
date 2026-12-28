import KSVacuum.NeumannStone
import KSVacuum.NeumannCauchy

/-!
# Dense range up to constants and a residual improvement criterion
-/

noncomputable section
open MeasureTheory Set Finset Real
namespace KSVacuum.Neumann

variable {I : Type} [DecidableEq I] [Fintype I]

variable {B : Box I} {P Q : Potential I}

/-- Mean-square approximation in ordinary volume. -/
def Approx (B : Box I) (P : Potential I) : Prop :=
  ∀ (f : Fn I) (ε : ℝ), 0 < ε →
    ∃ (v : Test B) (a : ℝ), B.J ((f - (v.D P + a • 1))^2) < ε

theorem base (B : Box I) (P : Potential I) : Approx B (P.scaled 0) := by
  intro f ε hε
  have m := B.mass_pos
  let δ := ε/2 / B.J 1
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨g, hg, h⟩ := B.uniform f (Real.sqrt_pos.mpr hd)
  obtain ⟨v, a, rfl⟩ := B.waves_range P hg
  refine ⟨v, a, lt_of_le_of_lt (B.mono (g := δ • 1) ?_) ?_⟩
  · intro x hx
    rw [pow_apply, sub_apply, smul_apply, smul_eq_mul, one_apply, mul_one]
    exact (sq_le_sq.mpr ((h x hx).le.trans (le_abs_self _))).trans_eq (Real.sq_sqrt hd.le)
  · rw [map_smul, smul_eq_mul, show δ * B.J 1 = ε/2 from div_mul_cancel₀ _ m.ne']
    linarith

/-- A single relative improvement suffices. Apply it to the residual at
a test whose error is within a factor of two of the infimum. -/
theorem improve (h : ∀ f : Fn I, 0 < B.J (f^2) →
    ∃ (v : Test B) (a : ℝ), B.J ((f - (v.D P + a • 1))^2) < B.J (f^2)/2) :
    Approx B P := by
  intro f ε hε
  by_contra! k
  let S := {r : ℝ | ∃ (v : Test B) (a : ℝ), B.J ((f - (v.D P + a • 1))^2) = r}
  have ne : S.Nonempty := ⟨_, Test.zero B, 0, rfl⟩
  have lb : ε ∈ lowerBounds S := by
    rintro _ ⟨v,a,rfl⟩
    exact k v a
  have pos := hε.trans_le (le_csInf ne lb)
  obtain ⟨_, ⟨v,a,rfl⟩, e⟩ := exists_lt_of_csInf_lt ne (show sInf S < 2*sInf S by linarith)
  obtain ⟨u,b,r⟩ := h _ (hε.trans_le (k v a))
  have q := csInf_le (show BddBelow S from ⟨ε,lb⟩)
    (show B.J ((f - ((v.plus u).D P + (a+b) • 1))^2) ∈ S from ⟨_,_,rfl⟩)
  rw [Test.D_plus, add_smul, add_add_add_comm (v.D P), ← sub_sub] at q
  linarith

/-- Stability under a perturbation controlled by the old graph norm.
The bound includes a free constant in the output. -/
theorem advance (hP : Approx B P) (h : ∀ (v : Test B) (a : ℝ),
    B.J ((v.D Q - v.D P)^2) ≤ B.J ((v.D P + a • 1)^2) / 32) : Approx B Q := by
  apply improve
  intro f hf
  obtain ⟨v,a,e⟩ := hP f (B.J (f^2)/16) (by positivity)
  refine ⟨v,a,?_⟩
  let g := v.D P + a • 1
  have b := sq_sub B.sq f (f-g)
  rw [sub_sub_cancel] at b
  have q := sq_sub B.sq (f-g) (v.D Q - v.D P)
  rw [show f - g - (v.D Q - v.D P) = f - (v.D Q + a • 1) by unfold g; abel] at q
  unfold g at b q
  linarith [h v a]

end KSVacuum.Neumann
