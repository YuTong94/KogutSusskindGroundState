import KSVacuum.MicroHeatSpectral

/-!
# Composition and marginalization of continuous one-link kernels
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

open Quadrature.Hopf
open Function (uncurry)

abbrev LinkKernel := GroupQ → GroupQ → ℝ

def chain (μ : Measure GroupQ) (f g : LinkKernel) (p q : GroupQ) :=
  ∫ z, f p z * g z q ∂μ

def mass (μ : Measure GroupQ) (f : LinkKernel) (p : GroupQ) :=
  ∫ q, f p q ∂μ

variable {f g k : LinkKernel} (μ ν : Measure GroupQ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  (hf : Continuous (uncurry f)) (hg : Continuous (uncurry g)) (hk : Continuous (uncurry k))

include hf

theorem continuous_first (p : GroupQ) : Continuous (f p) :=
  hf.comp (show Continuous (fun z : GroupQ => (p,z)) from continuous_const.prodMk continuous_id)

theorem continuous_second (q : GroupQ) : Continuous (fun z => f z q) :=
  hf.comp (show Continuous (fun z : GroupQ => (z,q)) from continuous_id.prodMk continuous_const)

theorem continuous_mass : Continuous (mass μ f) := by
  have e := continuous_parametric_integral_of_continuous (μ := μ) hf isCompact_univ
  rw [Measure.restrict_univ] at e
  exact e

include hg

theorem continuous_chain : Continuous (uncurry (chain μ f g)) := by
  have h : Continuous (uncurry (fun x : GroupQ × GroupQ => fun z => f x.1 z * g z x.2)) :=
    (hf.comp (continuous_fst.fst.prodMk continuous_snd)).mul
      (hg.comp (continuous_snd.prodMk continuous_fst.snd))
  have e := continuous_parametric_integral_of_continuous (μ := μ) h isCompact_univ
  rw [Measure.restrict_univ] at e
  exact e

theorem mass_chain (p : GroupQ) :
    mass ν (chain μ f g) p = ∫ z, f p z * mass ν g z ∂μ := by
  have d : Continuous (uncurry (fun z q => f p z * g z q)) :=
    ((continuous_first hf p).comp continuous_fst).mul hg
  have m := integral_integral_swap (μ := μ) (ν := ν) (int_compact d)
  simp_rw [integral_const_mul] at m
  exact m.symm

include hk in
theorem chain_assoc : chain ν (chain μ f g) k = chain μ f (chain ν g k) := by
  funext p q
  have d : Continuous (uncurry (fun x z => f p x * g x z * k z q)) :=
    (((continuous_first hf p).comp continuous_fst).mul hg).mul
      ((continuous_second hk q).comp continuous_snd)
  have m := integral_integral_swap (μ := μ) (ν := ν) (int_compact d)
  simp_rw [integral_mul_const,mul_assoc,integral_const_mul] at m
  exact m.symm

end KSVacuum.Physical.PW.Micro
