import KSVacuum.RingSlice

/-!
# Reducing the matching problem to sampled traces and spatial laws

Only the two strengths 1 and 1/2 are used. The smaller strength requires
an upper comparison. A tolerance of 1/100 at each time suffices.
-/

noncomputable section
open Real MeasureTheory
namespace KSVacuum.Weak
open Oscillator

variable {N m : ℕ} {hm : 1 < m} {hn : 0 < N}
  {x t δ A C : ℝ} {S G : HeatSpectrum} {p : Parameters}

structure Inputs (m : ℕ) (hm : 1 < m) {N : ℕ} (hn : 0 < N)
    (S G : HeatSpectrum) (x t δ A : ℝ) (p : Parameters) where
  physical : Rings t δ 1 (S.logZ t)
  gaussian : Rings t δ 1 (G.logZ t)
  full : |physical.L 0 - (t*A + gaussian.L 0)| ≤ 1/100
  half : physical.half 0 ≤ t*A + gaussian.half 0 + 1/100
  one : OneRing hn (Plan.manuscript m hm N).2 t (1/2) (gaussian.half 0)
  physical_laws : ∀ j, PhysicalSlice m hm hn x (physical.L 0) (physical.L j)
    (physical.P j) (physical.M j) p
  gaussian_laws : ∀ j, GaussianSlice m hm hn (gaussian.P j) (gaussian.M j)

def logCost (q : Threshold) (m : ℕ) := traceCost 1 + 2*(q.T+1) * groundCost m

theorem groundCost_nonneg (m : ℕ) : 0 ≤ groundCost m := by unfold groundCost; positivity

theorem logCost_nonneg (q : Threshold) (m : ℕ) : 0 ≤ logCost q m :=
  add_nonneg (traceCost_nonneg _) (mul_nonneg (by linarith [q.pos]) (groundCost_nonneg _))

def Inputs.toMatched (h : Inputs m hm hn S G x t δ A p) (q : Threshold)
    (hm' : 36 ≤ m) (hx : 0 < x) (hs : Control m p x) (ht : 1 ≤ t) (ht' : t ≤ 2*(q.T+1))
    (he : G.level 0 = vacuumEnergy hn (Plan.manuscript m hm N).2 1) :
    Matched S G t δ A where
  physical := h.physical
  reference := h.gaussian
  e := 1/100
  full := h.full
  half := h.half
  u := logCost q m
  u_nonneg := logCost_nonneg _ _
  envelope := by
    have e := h.one.bound zero_lt_one ht (by norm_num)
    have f := continuum_lower hn m hm (zero_lt_one.trans_le ht) zero_le_one le_rfl he
    unfold logCost
    linarith only [e,f,mul_le_mul_of_nonneg_right ht' (groundCost_nonneg m)]
  Cg := 64*m
  Cp := gradientCost m
  E := 1
  Cg_nonneg := by positivity
  Cp_nonneg := gradientCost_nonneg _
  E_nonneg := zero_le_one
  gaussianGradient j := (h.gaussian_laws j).gradient
  physicalGradient j hj := (h.physical_laws j).gradient hm' hs hx hj

def budget (q : Threshold) (m : ℕ) (C : ℝ) :=
  4 * (64*(m:ℝ)) * logCost q m +
  2*C*(logCost q m + 2*(1/100) + 1) + 2*(q.T+1)

def meshCap (q : Threshold) (m : ℕ) (C : ℝ) := min (1/32) (1/(1+budget q m C))

theorem budget_nonneg (q : Threshold) (m : ℕ) (hC : 0 ≤ C) : 0 ≤ budget q m C := by
  have := logCost_nonneg q m
  have ht := zero_lt_one.trans_le q.pos
  unfold budget
  positivity

theorem meshCap_pos (q : Threshold) (m : ℕ) (hC : 0 ≤ C) : 0 < meshCap q m C := by
  have := budget_nonneg q m hC
  unfold meshCap
  positivity

theorem small_budget {q : Threshold} (hC : 0 ≤ C) (hd : 0 < δ) (hs : δ ≤ meshCap q m C) :
    32*δ ≤ 1 ∧ δ^2 * budget q m C ≤ 1 := by
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hs
  have hb := budget_nonneg q m hC
  rw [le_div_iff₀ (by positivity)] at h₂
  refine ⟨by linarith, ?_⟩
  have h : δ^2 ≤ δ := by nlinarith
  linarith [mul_le_mul_of_nonneg_right h hb]

end KSVacuum.Weak
