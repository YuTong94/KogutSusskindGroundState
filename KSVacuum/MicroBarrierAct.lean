import KSVacuum.MicroHeatPower

/-!
# The stopped positive transition on continuous scalar profiles
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

namespace Barrier
open Quadrature.Hopf Function
variable {I : Type} [Fintype I]

def act (D : Set (LinkField I)) (K : FieldKernel I) (f : LinkField I → ℝ) (X : LinkField I) :=
  ∫ Y in D, K X Y * f Y ∂lawField I

variable {D : Set (LinkField I)} {K : FieldKernel I} {f g : LinkField I → ℝ}
  (c : Continuous (uncurry K))
include c

theorem act_continuous (h : Continuous f) (D : Set (LinkField I)) :
    Continuous (act D K f) := by
  have k : Continuous (uncurry (fun X Y => K X Y * f Y)) :=
    c.mul (h.comp continuous_snd)
  have e := continuous_parametric_integral_of_continuous
    (μ := (lawField I).restrict D) k isCompact_univ
  rw [Measure.restrict_univ] at e
  exact e

theorem act_integrable (h : Continuous f) (D : Set (LinkField I)) (X : LinkField I) :
    Integrable (fun Y => K X Y * f Y) ((lawField I).restrict D) :=
  int_compact ((field_left c X).mul h)

theorem stopped_continuous (D : Set (LinkField I)) (n : ℕ) :
    Continuous (uncurry (stepped D K n)) := by
  induction n with
  | zero => exact c
  | succ n ih =>
    have k : Continuous (uncurry (fun X : LinkField I × LinkField I =>
        fun Y => K X.1 Y * stepped D K n Y X.2)) :=
      (c.comp (continuous_fst.fst.prodMk continuous_snd)).mul
        (ih.comp (continuous_snd.prodMk continuous_fst.snd))
    have e := continuous_parametric_integral_of_continuous
      (μ := (lawField I).restrict D) k isCompact_univ
    rw [Measure.restrict_univ] at e
    exact e

theorem act_succ (h : Continuous f) (D : Set (LinkField I)) (n : ℕ) (X : LinkField I) :
    act D (stepped D K (n+1)) f X = act D K (act D (stepped D K n) f) X := by
  let μ := (lawField I).restrict D
  have k : Continuous (uncurry (fun Y Z => K X Y * stepped D K n Y Z * f Z)) :=
    (((field_left c X).comp continuous_fst).mul (stopped_continuous c D n)).mul
      (h.comp continuous_snd)
  have e := integral_integral_swap (μ := μ) (ν := μ) (int_compact k)
  simp_rw [integral_mul_const,mul_assoc,integral_const_mul] at e
  exact e.symm

theorem act_mono (d : MeasurableSet D) (h : Continuous f) (k : Continuous g)
    (x : LinkField I) (p : ∀ y, 0 ≤ K x y) (e : ∀ y ∈ D, f y ≤ g y) :
    act D K f x ≤ act D K g x := by
  apply integral_mono_ae (act_integrable c h D x) (act_integrable c k D x)
  filter_upwards [ae_restrict_mem d] with y hy
  exact mul_le_mul_of_nonneg_left (e y hy) (p y)

theorem act_restrict (d : MeasurableSet D) (h : Continuous f) (X : LinkField I)
    (p : ∀ Y, 0 ≤ K X Y) (e : ∀ Y, Y ∉ D → f Y ≤ 0) :
    (∫ Y, K X Y * f Y ∂lawField I) ≤ act D K f X := by
  have q : Integrable (fun Y => K X Y * f Y) (lawField I) :=
    int_compact ((field_left c X).mul h)
  rw [act,← integral_indicator d]
  apply integral_mono q (q.indicator d)
  intro Y
  by_cases m : Y ∈ D
  · rw [Set.indicator_of_mem m]
  rw [Set.indicator_of_notMem m]
  exact mul_nonpos_of_nonneg_of_nonpos (p Y) (e Y m)

end Barrier

end KSVacuum.Physical.PW.Micro
