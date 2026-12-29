import KSVacuum.MicroBarrierAct

/-!
# Contraction of errors by the magnetic transition before exit
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

namespace Barrier
open Quadrature.Hopf
variable {I : Type} [Fintype I]

structure SubMarkov (K : FieldKernel I) : Prop where
  cont : Continuous (Function.uncurry K)
  positive : ∀ X Y, 0 ≤ K X Y
  bound : ∀ X, (∫ Y, K X Y ∂lawField I) ≤ 1

theorem magnetic_submarkov {V : LinkField I → ℝ} {a h : ℝ} (ha : 0 < a) (hh : 0 < h)
    (v : Continuous V) (p : ∀ X, 0 ≤ V X) (small : a*h ≤ 1) :
    SubMarkov (magneticStep a h V) := by
  have k := magnetic_continuous ha hh v
  refine ⟨k,fun X Y => (magnetic_range ha hh p small X Y).1,fun X => ?_⟩
  have d := mul_pos ha hh
  exact (integral_mono (int_compact (field_left k X))
    (int_compact (field_left (free_continuous d) X))
    (fun Y => (magnetic_range ha hh p small X Y).2)).trans_eq (free_mass d X)

variable {K : FieldKernel I} {D : Set (LinkField I)} (k : SubMarkov K)
include k

theorem SubMarkov.error {f g : LinkField I → ℝ} {b : ℝ}
    (d : MeasurableSet D) (h : Continuous f) (c : Continuous g)
    (hb : 0 ≤ b) (e : ∀ Y ∈ D, f Y ≤ g Y + b) (X : LinkField I) :
    act D K f X ≤ act D K g X + b := by
  have t := field_left k.cont X
  have w := (setIntegral_le_integral (s := D) (μ := lawField I) (int_compact t)
    (ae_of_all _ (k.positive X))).trans (k.bound X)
  have r : Continuous (fun Y => g Y + b) := c.add continuous_const
  refine (act_mono k.cont d h r X (k.positive X) e).trans ?_
  unfold act
  have q : Integrable (fun Y => K X Y * b) ((lawField I).restrict D) :=
    int_compact (t.mul continuous_const)
  simp_rw [mul_add]
  rw [integral_add (act_integrable k.cont c D X) q,integral_mul_const]
  exact add_le_add le_rfl (mul_le_of_le_one_left hb w)

theorem SubMarkov.stopped (D : Set (LinkField I)) (n : ℕ) (X Y : LinkField I) :
    0 ≤ stepped D K n X Y := by
  induction n generalizing X with
  | zero => exact k.positive X Y
  | succ n ih =>
    rw [stepped]
    exact integral_nonneg fun Z => mul_nonneg (k.positive X Z) (ih Z)

theorem SubMarkov.compare (D : Set (LinkField I)) (n : ℕ) (X Y : LinkField I) :
    stepped D K n X Y ≤ stepped Set.univ K n X Y := by
  induction n generalizing X with
  | zero => exact le_rfl
  | succ n ih =>
    rw [stepped,stepped,Measure.restrict_univ]
    refine le_trans ?_ (setIntegral_le_integral (s := D)
      (field_integrable k.cont (stopped_continuous k.cont Set.univ n) X Y)
      (ae_of_all _ (fun Z => mul_nonneg (k.positive X Z) (k.stopped Set.univ n Z Y))))
    exact integral_mono
      (act_integrable k.cont (field_right (stopped_continuous k.cont D n) Y) D X)
      (act_integrable k.cont (field_right (stopped_continuous k.cont Set.univ n) Y) D X)
      (fun Z => mul_le_mul_of_nonneg_left (ih Z) (k.positive X Z))

end Barrier

end KSVacuum.Physical.PW.Micro
