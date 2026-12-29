import KSVacuum.RectJetLog
import KSVacuum.RectTensorLimit

/-!
# Higher derivatives of each ordered tuple of colour slots
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.Jets

open Finset
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {A : Type} [NormedRing A] [NormedAlgebra ℝ A]
    {n r : ℕ} {C D K L : ℝ}
open Atlas
variable {U V : E → GroupQ}
open TreeChart
variable {N M T : ℕ} {W : E → Edge N M T → GroupQ}
  (h : ∀ e, Link n (fun t => W t e) D)
  (x : Vert N M T) (z : Fin 3 → ℤ) (i : Fin 3)

theorem Control.product {I : Type} (s : Finset I) {f : I → E → ℝ}
    (p : ∀ i ∈ s, Control n (f i) C D) :
    Control n (fun t => ∏ i ∈ s, f i t) (C^s.card) (s.card*D) := by
  induction s using Finset.induction_on with
  | empty =>
    simpa using (Control.const (E := E) (n := n) (1:ℝ) (by simp : ‖(1:ℝ)‖ ≤ 1))
  | @insert i s hi ih =>
    have a := (p i (mem_insert_self _ _)).mul (ih (fun j hj => p _ (mem_insert_of_mem hj)))
    simp only [Finset.prod_insert hi,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,
      pow_succ',add_mul,one_mul]
    rwa [add_comm (_*D) D]

theorem Control.left {f : E → ℝ} (p : Control n f C D) (a : ℝ) :
    Control n (fun t => a * f t) (|a| * C) D := by
  simpa only [zero_add] using (Control.const a (by rw [Real.norm_eq_abs] : ‖a‖ ≤ |a|)).mul p

open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow TreeChart.Series
variable {d : ℕ} (v : Energy.Lattice) (I : Slots d)
include h

theorem monomial_control (b : LogBound n C) :
    Control n (fun t => monomial v (W t) I)
      ((n.factorial*C)^d) (d*((6*reach v I+1)*D)) := by
  have p (i : Fin d) :
      Control n (fun t => Series.component v (W t) (I i)) (n.factorial*C) ((6*reach v I+1)*D) :=
    chi_bound h _ _ _ (within v I i) b (I i).2
  simpa only [monomial,card_univ,Fintype.card_fin] using
    Control.product Finset.univ (fun i _ => p i)

end KSVacuum.Haar.Forest.Rect.Jets
