import KSVacuum.MeasurableLinks
import KSVacuum.ReferenceSpectrum

/-!
# Data at one insertion for the two families of traces

Each refinement has its own underlying measure. Failure probabilities
are needed at a single slice in each measure, uniformly in the mesh.
-/

noncomputable section
open MeasureTheory Real
namespace KSVacuum.Weak
variable {m N : ℕ} {hm : 1 < m} {hn : 0 < N} {x L₀ L P M : ℝ} {p : Parameters}

def kineticGradient (m : ℕ) (hm : 1 < m) {N : ℕ} (hn : 0 < N) (x : ℝ) (A : Links) :=
  x * (linkDirections hn A).gradientSq (physicalPin m hm N x)

structure Observation (m : ℕ) (hm : 1 < m) {N : ℕ} (hn : 0 < N)
    (x L P M : ℝ) where
  Ω : Type
  [mΩ : MeasurableSpace Ω]
  μ : Measure Ω
  [finite : IsFiniteMeasure μ]
  A : Ω → Links
  unitary : ∀ ω, Unitary (A ω)
  periodic : ∀ ω, Periodic N (A ω)
  w : Ω → ℝ
  weight : ∀ ω, 0 ≤ w ω ∧ w ω ≤ 1
  measurable : RandomLinks A
  intG : Integrable (fun ω => w ω * kineticGradient m hm hn x (A ω)) μ
  intP : Integrable (fun ω => w ω * physicalPin m hm N x (A ω)) μ
  momentG : (∫ ω, w ω * kineticGradient m hm hn x (A ω) ∂μ) = exp L * M
  momentP : (∫ ω, w ω * physicalPin m hm N x (A ω) ∂μ) = exp L * P

attribute [instance] Observation.mΩ Observation.finite

structure PhysicalSlice (m : ℕ) (hm : 1 < m) {N : ℕ} (hn : 0 < N)
    (x L₀ L P M : ℝ) (p : Parameters) extends Observation m hm hn x L P M where
  U : ℝ
  B : ℝ
  base : U - B ≤ L₀
  ratio : B ≤ p.D * R x ^ 7
  last : ℕ
  terminal : (last:ℝ) ≤ p.H * R x ^ 2
  a : ℕ → ℝ
  tails : Marginal (Plan.manuscript m hm N).2 last a A μ x U p.c

theorem PhysicalSlice.gradient (h : PhysicalSlice m hm hn x L₀ L P M p) (hm' : 36 ≤ m)
    (hs : Control m p x)
    (hx : 0 < x) (hd : L₀-L ≤ 1) : M ≤ gradientCost m * P + 1 := by
  have hP : 0 ≤ P := by
    apply nonneg_of_mul_nonneg_right _ (exp_pos L)
    rw [← h.momentP]
    exact integral_nonneg fun ω => mul_nonneg (h.weight ω).1
      (physicalPin_bounds m hm hx (h.unitary ω).ball).1
  have he := h.tails.first (Plan.manuscript_large m hm hm' N)
    (manuscript_pos hm hn) (Plan.manuscript_cost m hm N).1 p.pos hx hs.upper hs.tests
    h.unitary h.periodic (hs.last _ h.terminal)
  have hc : pinRate m hm N (radius (m^2)) * m ≤ gradientCost m :=
    mul_le_mul_of_nonneg_right (rate_bound m hm N) (by positivity)
  exact (spatial_tilt m hm hm' hn hx h.unitary h.periodic (radius_ge (m^2)) h.weight
    (envelope_nonneg p.pos x) h.base hd (fun k _ => h.measurable.event _ _ k) he
    h.intG h.intP h.momentG h.momentP).trans
      (add_le_add (mul_le_mul_of_nonneg_right hc hP) (hs.penalty N hm h.B h.ratio))

open Oscillator

structure GaussianSlice (m : ℕ) (hm : 1 < m) {N : ℕ} (hn : 0 < N) (P M : ℝ) where
  [meas : MeasurableSpace (Space N)]
  [borel : BorelSpace (Space N)]
  ν : Measure (Space N)
  integrable : Integrable (potential hn (Plan.manuscript m hm N).2) ν
  momentP : P = ∫ u, potential hn (Plan.manuscript m hm N).2 u ∂ν
  momentG : M = ∫ u, ‖gradient (potential hn (Plan.manuscript m hm N).2) u‖^2 ∂ν

theorem GaussianSlice.gradient (h : GaussianSlice m hm hn P M) : M ≤ 64*m*P := by
  let := h.meas
  have := h.borel
  exact (h.momentG.trans_le (gradient_mean hn m hm h.integrable)).trans_eq
    (congrArg (fun x => 64*(m:ℝ)*x) h.momentP.symm)

end KSVacuum.Weak
