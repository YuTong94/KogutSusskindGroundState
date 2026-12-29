import KSVacuum.MicroHeatLimit

/-!
# Joint continuity in positive time and both endpoints
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

open Quadrature.Hopf

variable {A : Type} [TopologicalSpace A] {l : ℝ} {t : A → ℝ}

theorem oneLink_parametric {P Q : A → GroupQ} (hl : 0 < l) (w : ∀ x, l ≤ t x)
    (h : Continuous t) (p : Continuous P) (q : Continuous Q) :
    Continuous (fun x => oneLink (t x) (P x) (Q x)) := by
  have d : Continuous (fun x => classAngle (P x*(Q x)⁻¹)) :=
    classAngle_continuous.comp (p.mul q.inv)
  apply continuous_tsum (f := fun n x => radialTerm (t x) (classAngle (P x*(Q x)⁻¹)) n)
    _ (envelope_summable hl) (fun n x => radialTerm_bound hl.le (w x) _ n)
  intro n
  have b : Continuous (fun x => damping (t x) n) := (h.neg.mul continuous_const).rexp
  exact (b.mul continuous_const).mul ((angular_continuous n).comp d)

variable {I : Type} [Fintype I] {a : ℝ} {V : LinkField I → ℝ}
  {P Q : A → LinkField I}

theorem magnetic_parametric (ha : 0 < a) (v : Continuous V)
    (hl : 0 < l) (w : ∀ x, l ≤ t x) (h : Continuous t)
    (p : Continuous P) (q : Continuous Q) :
    Continuous (fun x => magneticStep a (t x) V (P x) (Q x)) := by
  have m : Continuous (fun x => freeDensity (a*t x) (P x) (Q x)) := by
    refine continuous_finsetProd _ fun i _ => ?_
    exact oneLink_parametric (mul_pos ha hl) (fun x => mul_le_mul_of_nonneg_left (w x) ha.le)
      (continuous_const.mul h) ((continuous_apply i).comp p) ((continuous_apply i).comp q)
  have b : Continuous (fun x => -(t x/(2*a))) := (h.div_const _).neg
  exact ((b.mul (v.comp p)).rexp.mul m).mul (b.mul (v.comp q)).rexp

variable [FirstCountableTopology A] [LocallyCompactSpace A]

theorem dyadic_parametric (ha : 0 < a) (v : Continuous V) (n : ℕ)
    (hl : 0 < l) (w : ∀ x, l ≤ t x) (h : Continuous t)
    (p : Continuous P) (q : Continuous Q) :
    Continuous (fun x => dyadicKernel a V n (t x) (P x) (Q x)) := by
  induction n generalizing A l with
  | zero => exact magnetic_parametric ha v hl w h p q
  | succ n ih =>
    have f : Continuous (fun z : A × LinkField I => t z.1/2) :=
      (h.comp continuous_fst).div_const 2
    have b (z : A × LinkField I) : l/2 ≤ t z.1/2 := by linarith only [w z.1]
    have k : Continuous (Function.uncurry (fun x Y =>
        dyadicKernel a V n (t x/2) (P x) Y * dyadicKernel a V n (t x/2) Y (Q x))) :=
      (ih (half_pos hl) b f (p.comp continuous_fst) continuous_snd).mul
        (ih (half_pos hl) b f continuous_snd (q.comp continuous_fst))
    have e := continuous_parametric_integral_of_continuous (μ := lawField I) k isCompact_univ
    rw [Measure.restrict_univ] at e
    exact e

end KSVacuum.Physical.PW.Micro
