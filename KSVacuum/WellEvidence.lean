import KSVacuum.SeedScale
import KSVacuum.SpectralForm

/-!
# Single-well spectral comparison and initialization, §7.1

A pair of form domains, the normal-mode decomposition, and the local
coordinate and partition identities suffice. The uniform gap and the
accuracy of the seed are outputs.
-/

noncomputable section
open Real Finset
namespace KSVacuum.Well
open Oscillator

variable {N m : ℕ} {hn : 0 < N} {hm : 1 < m} {s C x : ℝ} {S R : HeatSpectrum}

structure Evidence (hm : 1 < m) (hn : 0 < N) (s C : ℝ) (S : HeatSpectrum) where
  R : HeatSpectrum
  E : Type
  [group : NormedAddCommGroup E]
  [innerE : InnerProductSpace ℂ E]
  modes : Reference E hn (Plan.manuscript m hm N).2 1 R
  H : Type
  [groupH : NormedAddCommGroup H]
  [innerH : InnerProductSpace ℂ H]
  P₀ : H → ℝ
  physical : SpectralForm H P₀ S.level
  F : Type
  [groupF : NormedAddCommGroup F]
  [innerF : InnerProductSpace ℂ F]
  G₀ : F → ℝ
  oscillator : SpectralForm F G₀ R.level
  forward : Cut hm hn s (delta C N s) .physical physical.discrete oscillator.discrete
  reverse : Cut hm hn s (delta C N s) .gaussian oscillator.discrete physical.discrete

attribute [instance] Evidence.group Evidence.innerE Evidence.groupH Evidence.innerH
  Evidence.groupF Evidence.innerF

def tolerance (C : ℝ) (m N : ℕ) (s : ℝ) := 10*C*(32+64*(m:ℝ))*N^12*s

theorem tolerance_eq : error (delta C N s) (height m N) = tolerance C m N s := by
  unfold error delta height tolerance
  ring

theorem ceiling {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (h : Reference E hn (Plan.manuscript m hm N).2 1 R) :
    R.level 0 + 9/10 ≤ height m N := by
  rw [reference_ground h]
  linarith [vacuum_ceiling hn m hm,height_ge m hn,
    show 0 ≤ (3+6*(m:ℝ))*N by positivity]

/-- For the upper bound on the excited level, it suffices that some
excited eigenvector has a nonzero component of occupation number two. -/
theorem second_ceiling {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (h : Reference E hn (Plan.manuscript m hm N).2 1 R)
    (he : ∃ j n, 0 < j ∧ (∑ i, n i) = (2:ℕ) ∧ inner ℂ (h.v j) (h.b n) ≠ 0) :
    R.level 1 ≤ height m N := by
  obtain ⟨j,n,hj,hn',hv⟩ := he
  apply (R.ordered hj).trans
  rw [h.eigen j n hv]
  have h₁ := sum_le_sum (s := univ) (fun i _ => mul_le_mul_of_nonneg_left
    (freq_upper hn m hm zero_le_one le_rfl i) (show (0:ℝ) ≤ n i by positivity))
  rw [← sum_mul,← Nat.cast_sum,hn'] at h₁
  unfold excitation
  push_cast at h₁
  linarith [vacuum_ceiling hn m hm,height_ge m hn]

namespace Evidence
variable (e : Evidence hm hn s C S) (hm' : 36 ≤ m) (hs : 0 < s)
  (hC : 30000 ≤ C) (h : Fits C m N s)

def seed := e.reverse.transfer e.oscillator.discrete.ground

include e hm' hs hC h

theorem gap : |S.level 0 - e.R.level 0| ≤ tolerance C m N s ∧ 7/10 ≤ S.gap := by
  have w := window hn hs hC h
  rw [← tolerance_eq]
  exact w.gap (ceiling e.modes) (reference_gap e.modes)
    (e.forward.toTransfer hm' hs hC w.delta (by linarith [w.small]) le_rfl)
    (e.reverse.toTransfer hm' hs hC w.delta (by linarith [w.small]) le_rfl)

theorem semiclassical
    (he : ∃ j n, 0 < j ∧ (∑ i, n i) = (2:ℕ) ∧ inner ℂ (e.modes.v j) (e.modes.b n) ≠ 0) :
    |S.level 0 - e.R.level 0| ≤ tolerance C m N s ∧
    |S.level 1 - e.R.level 1| ≤ tolerance C m N s := by
  have w := window hn hs hC h
  rw [← tolerance_eq]
  exact w.semiclassical (second_ceiling e.modes he)
    (e.forward.toTransfer hm' hs hC w.delta (by linarith [w.small]) le_rfl)
    (e.reverse.toTransfer hm' hs hC w.delta (by linarith [w.small]) le_rfl)

theorem initialization :
    e.seed ≠ 0 ∧ e.P₀ e.seed ≤ (e.R.level 0 + tolerance C m N s)*‖e.seed‖^2 ∧
    ∃ z : ℂ, ‖z‖ = 1 ∧
      ‖z • e.physical.v 0 - unitVector e.seed‖^2 ≤ 40/7*tolerance C m N s := by
  have w := window hn hs hC h
  let v := e.reverse.toTransfer hm' hs hC w.delta (by linarith [w.small]) le_rfl
  let u := e.forward.toTransfer hm' hs hC w.delta (by linarith [w.small]) le_rfl
  have he := ceiling e.modes
  have k := w.seed (show e.R.level 0 ≤ height m N by linarith) v
  rw [← tolerance_eq]
  exact ⟨k.1,k.2,w.preparation he (reference_gap e.modes) u v⟩

end Evidence

theorem small_count (hm : 1 < m) (hm' : 36 ≤ m) (hC : 30000 ≤ C) :
    Weak.small (fun x => ∀ {N : ℕ} (hn : 0 < N) (S : HeatSpectrum),
      (N:ℝ) < (m:ℝ)^2*Weak.R x^2 → Evidence hm hn (radius x) C S → 7/10 ≤ S.gap) := by
  apply (fits_small C hC m).mono
  intro x hx _ h N hn S hN e
  exact (e.gap hm' (radius_pos hx) hC (h hN)).2

end KSVacuum.Well
