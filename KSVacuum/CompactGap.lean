import KSVacuum.RowMass
import KSVacuum.Terminal

/-!
# Compact-volume gap from the two stopping scales

The first scale fixes C*, before the second scale and its threshold h
are chosen. HeatSpectrum uses box units, so 2t and 4t in the path
description correspond to 2t/x and 4t/x here.
-/

noncomputable section
open Real MeasureTheory
namespace KSVacuum.Transfer

variable {S : HeatSpectrum} {x₀ x t E B b a A : ℝ}

def traceCap (E B b : ℝ) := exp (2*(E + log 2) + (E+B+b))

def compactConstant (x₀ E B b a : ℝ) :=
  x₀ * separation (sqrt (a / traceCap E B b)) / 2

theorem compactConstant_pos (hx : 0 < x₀) (ha : 0 < a) :
    0 < compactConstant x₀ E B b a := by
  have h : 0 < traceCap E B b := exp_pos _
  exact div_pos (mul_pos hx (separation_pos (sqrt_pos.2 (div_pos ha h)))) (by norm_num)

theorem compact_trace (ht : 0 < t) (hx : 0 < x)
    (h₁ : FirstScale (S.Z (2*t/x)) (2*t*A) E B b)
    (h₂ : FirstScale (S.Z (4*t/x)) (4*t*A) E B b) :
    S.Q (2*t/x) ≤ traceCap E B b := by
  apply S.compact_bound (by positivity) (A := x*A)
  · rw [show 2*t/x * (x*A) = 2*t*A by field_simp]
    exact h₁.bounds.2
  · rw [show 2*(2*t/x) = 4*t/x by ring, show (4*t/x) * (x*A) = 4*t*A by field_simp]
    exact h₂.bounds.1

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [MeasureTheory.IsSeparable μ]

/-- This is the part requiring a genuine link between the spectral
and the two-plane representations. -/
structure Slab (r : Rows μ) (S : HeatSpectrum) (x t : ℝ) : Prop where
  contraction : ‖r.K‖ ≤ 1
  modes : ∃ u v : Space μ, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ inner ℝ u v = 0 ∧
    r.K u = u ∧ r.K v = exp (-t * (S.gap / x)) • v

theorem paired_gap (r s : Rows μ) (hs : r.K = s.K) (hx₀ : 0 < x₀) (hx : x₀ ≤ x)
    (ht : 0 < t) (ht' : t ≤ 2) (ha : 0 < a)
    (h₁ : FirstScale (S.Z (2*t/x)) (2*t*A) E B b)
    (h₂ : FirstScale (S.Z (4*t/x)) (4*t*A) E B b)
    (hk : Slab r S x t)
    (hj : r.Joins (S.Q (2*t/x)) a s) {p : ℝ}
    (hf : r.failureMass ≤ S.Q (2*t/x) * p)
    (hf' : s.failureMass ≤ S.Q (2*t/x) * p)
    (hp : p ≤ 1 / (1000000 * traceCap E B b)) :
    compactConstant x₀ E B b a ≤ S.gap := by
  have hx' := hx₀.trans_le hx
  have hc : 0 < traceCap E B b := exp_pos _
  have hq : 0 < S.Q (2*t/x) := zero_lt_one.trans_le (S.Q_ge_one (by positivity))
  have hb := compact_trace ht hx' h₁ h₂
  have hm := r.minorization hq ha hb hj
  have he : S.Q (2*t/x) * p ≤ 1/1000000 := by
    refine (mul_le_mul_of_nonneg_left hp hq.le).trans ?_
    rw [← mul_div_assoc, mul_one]
    field_simp
    exact hb
  have h := r.comparison (sqrt_pos.2 (div_pos ha hc)) hk.contraction hm
    (hf.trans he) (hf'.trans he) hs
  obtain ⟨u,v,hu,hv,ho,he,hv'⟩ := hk.modes
  exact h.compact_gap S hx₀ hx ht ht' hu hv ho he hv'

theorem compact_gap (r : Rows μ) (hx₀ : 0 < x₀) (hx : x₀ ≤ x)
    (ht : 0 < t) (ht' : t ≤ 2) (ha : 0 < a)
    (h₁ : FirstScale (S.Z (2*t/x)) (2*t*A) E B b)
    (h₂ : FirstScale (S.Z (4*t/x)) (4*t*A) E B b)
    (hk : Slab r S x t)
    (hj : r.Joins (S.Q (2*t/x)) a) {p : ℝ}
    (hf : r.failureMass ≤ S.Q (2*t/x) * p)
    (hp : p ≤ 1 / (1000000 * traceCap E B b)) :
    compactConstant x₀ E B b a ≤ S.gap :=
  paired_gap r r rfl hx₀ hx ht ht' ha h₁ h₂ hk hj hf hf hp

end KSVacuum.Transfer
