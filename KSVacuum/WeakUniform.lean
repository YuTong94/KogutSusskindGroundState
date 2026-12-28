import KSVacuum.WeakGap

/-!
# A threshold independent of N in the large-count weak regime
-/

noncomputable section
namespace KSVacuum.Weak
open Oscillator

structure Sample (m : ℕ) (hm : 1 < m) {N : ℕ} (hn : 0 < N) (p : Parameters)
    (q : Threshold) (c x : ℝ) (S : HeatSpectrum) where
  b : ℝ
  pos : 0 < b
  upper : b ≤ x / R x ^ 2
  G : HeatSpectrum
  E : Type
  [group : NormedAddCommGroup E]
  [inner : InnerProductSpace ℂ E]
  modes : Reference E hn (Plan.manuscript m hm N).2 1 G
  shift : ℝ
  first : Inputs m hm hn S G x (q.rounded (c*b/x)) (c*b/x) shift p
  second : Inputs m hm hn S G x (2*q.rounded (c*b/x)) (c*b/x) shift p

/-- Given the two sampled comparisons, the same threshold works for
every lattice size. No estimate at a growing number of time lengths
is needed. The scalar shift may depend on the lattice and the mesh. -/
theorem uniform {m : ℕ} (hm : 1 < m) (hm' : 36 ≤ m) (p : Parameters)
    (q : Threshold) {c : ℝ} (hc : 0 < c) :
    small (fun x => ∀ {N : ℕ} (hn : 0 < N) (S : HeatSpectrum),
      Sample m hm hn p q c x S → gapBound q ≤ S.gap) := by
  have e : small fun x => 0 < R x ∧ c ≤ meshCap q m (gradientCost m) * R x ^ 2 :=
    spacing_threshold q m hc (gradientCost_nonneg m)
  apply ((control hm p).and e).mono
  rintro x hx _ ⟨h,h₁,h₂⟩ N hn S s
  let := s.group
  let := s.inner
  obtain ⟨hd,hs⟩ := spacing hx hc h₁ s.pos s.upper h₂
  exact gap hm' hx h hd hs s.modes s.first s.second

end KSVacuum.Weak
