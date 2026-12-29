import KSVacuum.MicroHeatDyadic
import KSVacuum.MicroHeatBounds

/-!
# Compact field convolution and the free comparison kernel
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

open Function (uncurry)
open Quadrature.Hopf

variable {I : Type} [Fintype I] {F G H : FieldKernel I}

omit [Fintype I] in
theorem field_left (h : Continuous (uncurry F)) (P : LinkField I) : Continuous (F P) :=
  h.comp (show Continuous (fun Z : LinkField I => (P,Z)) from continuous_const.prodMk continuous_id)

omit [Fintype I] in
theorem field_right (h : Continuous (uncurry F)) (Q : LinkField I) :
    Continuous (fun P => F P Q) :=
  h.comp (show Continuous (fun Z : LinkField I => (Z,Q)) from continuous_id.prodMk continuous_const)

theorem field_continuous (hf : Continuous (uncurry F)) (hg : Continuous (uncurry G)) :
    Continuous (uncurry (fieldChain F G)) := by
  have h : Continuous (uncurry (fun X : LinkField I × LinkField I =>
      fun Z => F X.1 Z * G Z X.2)) :=
    (hf.comp (continuous_fst.fst.prodMk continuous_snd)).mul
      (hg.comp (continuous_snd.prodMk continuous_fst.snd))
  have e := continuous_parametric_integral_of_continuous (μ := lawField I) h isCompact_univ
  rw [Measure.restrict_univ] at e
  exact e

theorem field_assoc (hf : Continuous (uncurry F)) (hg : Continuous (uncurry G))
    (hh : Continuous (uncurry H)) :
    fieldChain (fieldChain F G) H = fieldChain F (fieldChain G H) := by
  funext P Q
  have d : Continuous (uncurry (fun X Z => F P X * G X Z * H Z Q)) :=
    (((field_left hf P).comp continuous_fst).mul hg).mul
      ((field_right hh Q).comp continuous_snd)
  have m := integral_integral_swap (μ := lawField I) (ν := lawField I) (int_compact d)
  simp_rw [integral_mul_const,mul_assoc,integral_const_mul] at m
  exact m.symm

theorem field_integrable (hf : Continuous (uncurry F)) (hg : Continuous (uncurry G))
    (P Q : LinkField I) :
    Integrable (fun Z => F P Z * G Z Q) (lawField I) :=
  int_compact ((field_left hf P).mul (field_right hg Q))

variable {t : ℝ} (ht : 0 < t) (u : t ≤ 1)
include ht

theorem free_continuous :
    Continuous (uncurry (freeDensity (I := I) t)) := by
  have e {K : GroupQ → GroupQ → ℝ} (hK : Continuous (uncurry K)) :
      Continuous (fun X : LinkField I × LinkField I => ∏ i, K (X.1 i) (X.2 i)) :=
    continuous_finsetProd _ fun i _ => hK.comp
      (show Continuous (fun X : LinkField I × LinkField I => (X.1 i,X.2 i)) by fun_prop)
  exact e (oneLink_continuous ht)

include u

theorem free_pos (P Q : LinkField I) : 0 < freeDensity t P Q :=
  prod_pos fun _ _ => oneLink_pos ht u _ _

theorem free_upper (P Q : LinkField I) :
    freeDensity t P Q ≤ (upperRatio * heatScale t) ^ Fintype.card I := by
  rw [← card_univ,← prod_const]
  exact prod_le_prod₀ (fun i _ => (oneLink_pos ht u (P i) (Q i)).le)
    (fun i _ => oneLink_max ht u (P i) (Q i))

end KSVacuum.Physical.PW.Micro
