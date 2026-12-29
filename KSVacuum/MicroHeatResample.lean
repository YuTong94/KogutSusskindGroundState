import KSVacuum.MicroHeatSplice
import KSVacuum.MicroHeatAverage
import KSVacuum.MicroHeatFiber

/-!
# Fubini identity for successively updating a subset of links
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

open Quadrature.Hopf Survival

variable {I : Type} {F : LinkField I → ℝ} {t : ℝ}

theorem heatOnLink_continuous [Fintype I] (ht : 0 < t) (c : Continuous F) (p : GroupQ) (e : I) :
    Continuous (fun X => heatAverage t p (F ∘ plug e X)) := by
  have a : Continuous (Function.uncurry
      (fun X q => oneLink t p q * (F ∘ plug e X) q)) :=
    ((oneLink_left ht p).comp continuous_snd).mul (c.comp (plug_continuous e))
  have d := continuous_parametric_integral_of_continuous (μ := probability) a isCompact_univ
  rw [Measure.restrict_univ] at d
  exact d

theorem splice_left (s : Finset I) (X : LinkField I) : Continuous (splice s X) :=
  (splice_continuous s).comp
    (show Continuous (fun Y : LinkField I => (X,Y)) from continuous_const.prodMk continuous_id)

variable [Fintype I]

theorem free_join (X : LinkField I) (e : I) (Y : Others e GroupQ) (q : GroupQ) :
    freeDensity t X (join e Y q) =
      (∏ j ∈ univ.erase e, oneLink t (X j) (join e Y 1 j)) * oneLink t (X e) q := by
  rw [freeDensity,← prod_erase_mul _ _ (mem_univ e),join_same]
  apply congrArg (fun z => z * oneLink t (X e) q)
  refine prod_congr rfl fun j hj => ?_
  rw [join_other e Y q j (mem_erase.mp hj).1,join_other e Y 1 j (mem_erase.mp hj).1]

omit [Fintype I] in
theorem plug_join (e : I) (Y : Others e GroupQ) (q : GroupQ) :
    plug e (join e Y q) = join e Y := by
  funext p j
  by_cases h : j = e
  · subst j
    rw [plug_self,join_same]
  rw [plug_other h,join_other e Y q j h,join_other e Y p j h]

theorem free_resample (ht : 0 < t) (c : Continuous F) (X : LinkField I) (e : I) :
    (∫ Y, freeDensity t X Y * F Y ∂lawField I) =
      ∫ Y, freeDensity t X Y * heatAverage t (X e) (F ∘ plug e Y) ∂lawField I := by
  have r := field_left (free_continuous ht) X
  have a : Integrable (fun Y => freeDensity t X Y * F Y) (lawField I) :=
    int_compact (r.mul c)
  have b : Integrable (fun Y => freeDensity t X Y *
      heatAverage t (X e) (F ∘ plug e Y)) (lawField I) :=
    int_compact (r.mul (heatOnLink_continuous ht c (X e) e))
  rw [(fiber_integral e (fun _ => probability) a).1,
    (fiber_integral e (fun _ => probability) b).1]
  refine integral_congr_ae (ae_of_all _ fun Y => ?_)
  simp_rw [free_join,plug_join]
  rw [integral_mul_const,integral_const_mul,oneLink_mass ht,mul_one]
  simp_rw [mul_assoc]
  rw [integral_const_mul]
  rfl

def freePartial (s : Finset I) (t : ℝ) (X : LinkField I) (F : LinkField I → ℝ) :=
  ∫ Y, freeDensity t X Y * F (splice s X Y) ∂lawField I

theorem freePartial_insert (ht : 0 < t) (c : Continuous F) (s : Finset I) (e : I) (X : LinkField I) :
    freePartial (insert e s) t X F =
      freePartial s t X (fun Z => heatAverage t (X e) (F ∘ plug e Z)) := by
  unfold freePartial
  have m := free_resample ht (c.comp (splice_left (insert e s) X)) X e
  refine m.trans ?_
  refine integral_congr_ae (ae_of_all _ fun Y => ?_)
  have d : (F ∘ splice (insert e s) X) ∘ plug e Y = F ∘ plug e (splice s X Y) := by
    funext q
    simp only [Function.comp_apply]
    apply congrArg F
    funext j
    by_cases hj : j = e
    · subst j
      simp [splice]
    simp [splice,hj,plug_other hj]
  exact congrArg (fun R => freeDensity t X Y * heatAverage t (X e) R) d

end KSVacuum.Physical.PW.Micro
