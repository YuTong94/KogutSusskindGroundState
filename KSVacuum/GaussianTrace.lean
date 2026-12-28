import KSVacuum.GaussianGradient
import KSVacuum.ZeroPoint
import KSVacuum.RingJensen

/-!
# Reference trace estimates with explicit representation hypotheses

The upper bound uses the projected trace inequality and a one-time
marginal after dropping the projection. The continuous lower bound only
uses the energy of the invariant ground state. For the refinement
estimate, the remaining analytic identities are stated in Rings.
-/

noncomputable section
open Real MeasureTheory Set
namespace KSVacuum.Oscillator
open Hodge
variable {N M : ℕ} {hn : 0 < N} {r : Plan N M} {a t α L δ : ℝ}

/-- Data needed from the unprojected positive ring. The sampled
distribution may have infinite base mass. Only the free nonconstant
oscillator trace must have finite mass. -/
structure OneRing (hn : 0 < N) (r : Plan N M) (t α L : ℝ) where
  ι : Type
  [terms : Fintype ι]
  [someTerm : Nonempty ι]
  Ω : Type
  [mΩ : MeasurableSpace Ω]
  μ : Measure Ω
  value : ι → Ω → Space N
  projected : exp L ≤ ∫ ω, exp (avg (fun i => -(t*α) * potential hn r (value i ω))) ∂μ
  finite : ∀ i, Integrable (fun ω => exp (-(t*α) * potential hn r (value i ω))) μ
  Ξ : Type
  [mΞ : MeasurableSpace Ξ]
  ν : Measure Ξ
  [mass : IsFiniteMeasure ν]
  free : ν.real univ = exp (-t * vacuumEnergy hn r 0) * partition (freeFreq hn r) t
  rest : ι → Ξ → Space N
  marginal : ∀ i,
    (∫ ω, exp (-(t*α) * potential hn r (value i ω)) ∂μ) =
      ∫ y, (2*π*t)⁻¹^3 * (∫ z : Six,
        exp (-(t*α/2)*pinMass r (field hn (embed hn z + rest i y)))) ∂ν

attribute [instance] OneRing.terms OneRing.someTerm OneRing.mΩ OneRing.mΞ OneRing.mass

def traceCost (a : ℝ) := max 0 (log (envelope a 3 a * (1/(a^6*(1/4)^3))))

theorem traceCost_nonneg (a : ℝ) : 0 ≤ traceCost a := le_max_left _ _

theorem OneRing.single (p : OneRing hn r t α L) (ht : 0 < t) (ha : 0 < α) :
    exp L ≤ (exp (-t * vacuumEnergy hn r 0) * partition (freeFreq hn r) t) * (1/(t^6*α^3)) := by
  apply p.projected.trans
  apply ring_jensen p.finite
  intro i
  rw [p.marginal]
  simp_rw [single_insertion hn r _ ht ha]
  rw [integral_const,p.free,smul_eq_mul]

theorem OneRing.bound (p : OneRing hn r t α L) (ha : 0 < a)
    (ht : a ≤ t) (hα : 1/4 ≤ α) : L ≤ traceCost a - t * vacuumEnergy hn r 0 := by
  have ht' := ha.trans_le ht
  have hα' : 0 < α := by linarith
  have hp : 0 < envelope a 3 a := exp_pos _
  have hd : 1/(t^6*α^3) ≤ 1/(a^6*(1/4)^3) := by
    apply div_le_div_of_nonneg_left zero_le_one (by positivity)
    gcongr
  rw [← exp_le_exp,sub_eq_neg_add,exp_add]
  apply (p.single ht' hα').trans
  rw [mul_assoc,neg_mul]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  apply (mul_le_mul (free_partition hn r ha ht) hd (by positivity) hp.le).trans
  have e := exp_le_exp.mpr (le_max_right (0:ℝ) (log (envelope a 3 a * (1/(a^6*(1/4)^3)))))
  rwa [exp_log (by positivity)] at e

theorem continuum_lower (hn : 0 < N) (m : ℕ) (hm : 1 < m)
    {S : HeatSpectrum} (ht : 0 < t) (ha : 0 ≤ α) (hu : α ≤ 1)
    (he : S.level 0 = vacuumEnergy hn (Plan.manuscript m hm N).2 α) :
    -t * (vacuumEnergy hn (Plan.manuscript m hm N).2 0 + groundCost m) ≤ S.logZ t := by
  apply le_trans _ (S.log_ground_lower ht)
  rw [he]
  exact mul_le_mul_of_nonpos_left (energy_bounds hn m hm ha hu).2 (by linarith)

theorem sampled_bounds (hn : 0 < N) (m : ℕ) (hm : 1 < m)
    {S : HeatSpectrum} (h0 : 0 < a) (ht : a ≤ t) (hd : 0 < δ) (ha : 1/4 ≤ α) (hu : α ≤ 1)
    (he : S.level 0 = vacuumEnergy hn (Plan.manuscript m hm N).2 α)
    (g : Rings t δ α (S.logZ t))
    (p : OneRing hn (Plan.manuscript m hm N).2 t α (g.L 0)) :
    -t * (vacuumEnergy hn (Plan.manuscript m hm N).2 0 + groundCost m) ≤ S.logZ t ∧
    S.logZ t ≤ g.L 0 ∧ g.L 0 ≤ traceCost a - t * vacuumEnergy hn (Plan.manuscript m hm N).2 0 :=
  ⟨continuum_lower hn m hm (h0.trans_le ht) (by linarith) hu he,
    g.lower hd 0,p.bound h0 ht ha⟩

theorem discretization (hn : 0 < N) (m : ℕ) (hm : 1 < m)
    {S : HeatSpectrum} (h0 : 0 < a) (ht : a ≤ t) (hd : 0 < δ) (ha : 1/2 ≤ α) (hu : α ≤ 1)
    (he : S.level 0 = vacuumEnergy hn (Plan.manuscript m hm N).2 α)
    (g : Rings t δ α (S.logZ t))
    (p : OneRing hn (Plan.manuscript m hm N).2 t (α/2) (g.half 0))
    [MeasurableSpace (Space N)] [BorelSpace (Space N)]
    (ν : ℕ → Measure (Space N))
    (hi : ∀ j, Integrable (potential hn (Plan.manuscript m hm N).2) (ν j))
    (hP : ∀ j, g.P j = ∫ u, potential hn (Plan.manuscript m hm N).2 u ∂ν j)
    (hM : ∀ j, g.M j = ∫ u, ‖gradient (potential hn (Plan.manuscript m hm N).2) u‖^2 ∂ν j) :
    0 ≤ g.L 0 - S.logZ t ∧
      g.L 0 - S.logZ t ≤ δ^2 * (2*α*(64*(m:ℝ))*(traceCost a+t*groundCost m)) / 12 := by
  have ht' := h0.trans_le ht
  apply g.gaussian_trace ht' hd (by linarith) (by positivity)
    (traceCost_nonneg _) (by unfold groundCost; positivity)
    (p.bound h0 ht (by linarith)) (continuum_lower hn m hm ht' (by linarith) hu he)
  intro j
  rw [hM,hP]
  exact gradient_mean hn m hm (hi j)

end KSVacuum.Oscillator
