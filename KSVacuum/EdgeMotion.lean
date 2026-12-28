import KSVacuum.Motion

/-!
# Left and inverse-right motions of a link

The latter are obtained by conjugating by simultaneous inversion.
Right generators thus have the same total quadratic cost as the left ones.
-/

noncomputable section
open Filter Topology MeasureTheory
namespace KSVacuum.Physical
open Haar

variable {N : ℕ} (hn : 0 < N) (i : Generator N)

def leftMotion : Motion hn where
  op := flow hn i
  zero := orbit_zero hn i
  cont := flow_continuous hn i
  rate := partialD hn .full i
  diff v := (smooth v i).hasDerivAt
  commute c t v := c.commute (shift_preserves hn i t) v

def rightMotion : Motion hn where
  op t := (invert N).comp ((flow hn i t).comp (invert N))
  zero v := by
    change invert N (orbit hn i (invert N v) 0) = _
    rw [orbit_zero,involutive]
  cont v := by
    have k := ((invert N).continuous.tendsto _).comp (flow_continuous hn i (invert N v))
    rw [involutive] at k
    exact k
  rate v := invert N (partialD hn .full i (reverseAll hn v))
  diff v := ((invert N).toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt _
    (smooth (reverseAll hn v) i).hasDerivAt
  commute c t v := by
    have a (w : Hilbert N) : invert N (c.apply w) = c.apply (invert N w) :=
      c.commute (invert_law N) w
    have b (w : Hilbert N) : flow hn i t (c.apply w) = c.apply (flow hn i t w) :=
      c.commute (shift_preserves hn i t) w
    simp only [LinearIsometry.coe_comp,Function.comp_apply,a,b]

theorem right_total (v : States hn .full) :
    ∑ i, ‖(rightMotion hn i).rate v‖^2 = casimir v := by
  have e (i : Generator N) : ‖(rightMotion hn i).rate v‖ =
      ‖partialD hn .full i (reverseAll hn v)‖ := (invert N).norm_map _
  simp_rw [e]
  exact reversed_electric hn v

structure Acts {hn : 0 < N} (A : Motion hn) (t : ℝ) (T : Config N → Config N) : Prop where
  measure : MeasurePreserving T (law N) (law N)
  value : ∀ v, ⇑(A.op t v) =ᵐ[law N] v ∘ T

theorem Acts.combine {hn : 0 < N} {A B : Motion hn} {t : ℝ} {T S : Config N → Config N}
    (h : Acts A t T) (k : Acts B t S) : Acts (A.combine B) t (S ∘ T) where
  measure := k.measure.comp h.measure
  value v := (h.value (B.op t v)).trans (h.measure.quasiMeasurePreserving.ae_eq_comp (k.value v))

theorem left_acts (t : ℝ) : Acts (leftMotion hn i) t (shift hn i t) :=
  ⟨shift_preserves hn i t,fun v => orbit_ae hn i v t⟩

def rightShift (t : ℝ) (U : Config N) := U * (rotation hn i t)⁻¹

theorem invert_value (v : Hilbert N) : ⇑(invert N v) =ᵐ[law N] v ∘ Inv.inv :=
  Lp.coeFn_compMeasurePreserving v (invert_law N)

theorem invert_precomp {v : Hilbert N} {f : Config N → ℂ} (e : ⇑v =ᵐ[law N] f) :
    ⇑(invert N v) =ᵐ[law N] f ∘ Inv.inv :=
  (invert_value v).trans ((invert_law N).quasiMeasurePreserving.ae_eq_comp e)

theorem right_acts (t : ℝ) : Acts (rightMotion hn i) t (rightShift hn i t) := by
  have e : rightShift hn i t = Inv.inv ∘ shift hn i t ∘ Inv.inv := by
    funext U
    simp [rightShift,shift,mul_inv_rev]
  rw [e]
  have a := invert_law N
  have b := shift_preserves hn i t
  refine ⟨a.comp (b.comp a),fun v => ?_⟩
  have h : ⇑(orbit hn i (invert N v) t) =ᵐ[law N] (v ∘ Inv.inv) ∘ shift hn i t :=
    (orbit_ae hn i (invert N v) t).trans (b.quasiMeasurePreserving.ae_eq_comp (invert_value v))
  have k := invert_precomp h
  rw [Function.comp_assoc,Function.comp_assoc] at k
  exact k

end KSVacuum.Physical
