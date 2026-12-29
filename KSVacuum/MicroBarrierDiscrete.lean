import KSVacuum.MicroBarrierOrder
import KSVacuum.MicroBarrierTime

/-!
# Comparison with every finite stopped mesh
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

namespace Barrier

variable {I : Type} [Fintype I] {K : FieldKernel I} {D : Set (LinkField I)}
  {U : ℝ → LinkField I → ℝ} {l r t ε : ℝ}

def Step (D : Set (LinkField I)) (K : FieldKernel I) (l r t ε : ℝ)
    (U : ℝ → LinkField I → ℝ) :=
  ∀ s, l ≤ s → s+t ≤ r → ∀ X ∈ D, U (s+t) X ≤ act D K (U s) X + t*ε

theorem Step.iterate (h : Step D K l r t ε U) (k : SubMarkov K)
    (d : MeasurableSet D) (c : Joint l r U) (ht : 0 < t) (hε : 0 ≤ ε)
    (n : ℕ) (v : l + ((n:ℝ)+1)*t ≤ r) (X : LinkField I) (hx : X ∈ D) :
    U (l + ((n:ℝ)+1)*t) X ≤ act D (stepped D K n) (U l) X + ((n:ℝ)+1)*t*ε := by
  induction n generalizing X with
  | zero =>
    rw [Nat.cast_zero,zero_add,one_mul] at v ⊢
    exact h l le_rfl v X hx
  | succ n ih =>
    rw [Nat.cast_succ,add_mul _ 1 t,one_mul,← add_assoc] at v ⊢
    have y : l + ((n:ℝ)+1)*t ≤ r := by linarith
    have z : l ≤ l + ((n:ℝ)+1)*t := le_add_of_nonneg_right (by positivity)
    have m : Continuous (U l) := c.at_time ⟨le_rfl,z.trans y⟩
    have b := k.error d (c.at_time ⟨z,y⟩)
      (act_continuous (stopped_continuous k.cont D n) m D)
      (show 0 ≤ ((n:ℝ)+1)*t*ε by positivity) (ih y) X
    rw [act_succ k.cont m]
    linarith only [b,h _ z v X hx]

theorem Step.endpoint (h : Step D K l r t ε U) (k : SubMarkov K)
    (d : MeasurableSet D) (c : Joint l r U) (ht : 0 < t) (hε : 0 ≤ ε)
    (n : ℕ) (v : ((n:ℝ)+1)*t = r-l) (X : LinkField I) (hx : X ∈ D) :
    U r X ≤ act D (stepped D K n) (U l) X + (r-l)*ε := by
  have b := h.iterate k d c ht hε n (by rw [v]; linarith) X hx
  rw [v,show l+(r-l) = r by ring] at b
  exact b

end Barrier

end KSVacuum.Physical.PW.Micro
