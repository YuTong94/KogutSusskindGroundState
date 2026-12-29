import KSVacuum.RectJetEnvelope

/-!
# Termwise differentiation of a uniformly dominated kernel series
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
variable {I : Type} {f : I → E → F} {a : ℕ → I → ℝ}

structure Majorized (n : ℕ) (f : I → E → F) (a : ℕ → I → ℝ) : Prop where
  smooth : ∀ i, ContDiff ℝ n (f i)
  sum : ∀ j, j ≤ n → Summable (a j)
  bound : ∀ j, j ≤ n → ∀ i x, ‖iteratedFDeriv ℝ j (f i) x‖ ≤ a j i

theorem Majorized.absolute (h : Majorized n f a) (p : r ≤ n) (x : E) :
    Summable (fun i => ‖iteratedFDeriv ℝ r (f i) x‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => h.bound _ p i x) (h.sum _ p)

variable [CompleteSpace F]

theorem Majorized.regular (h : Majorized n f a) :
    ContDiff ℝ n (fun x => ∑' i, f i x) := by
  exact contDiff_tsum (N := n) (v := a) (fun i => by exact_mod_cast h.smooth i)
    (fun j p => h.sum j (by exact_mod_cast p))
    (fun j i x p => h.bound j (by exact_mod_cast p) i x)

theorem Majorized.exchange (h : Majorized n f a) (p : r ≤ n) (x : E) :
    iteratedFDeriv ℝ r (fun y => ∑' i, f i y) x = ∑' i, iteratedFDeriv ℝ r (f i) x := by
  exact iteratedFDeriv_tsum_apply (N := n) (v := a) (fun i => by exact_mod_cast h.smooth i)
    (fun j p => h.sum j (by exact_mod_cast p))
    (fun j i x p => h.bound j (by exact_mod_cast p) i x) (by exact_mod_cast p) x

theorem Majorized.estimate (h : Majorized n f a) (p : r ≤ n) (x : E) :
    ‖iteratedFDeriv ℝ r (fun y => ∑' i, f i y) x‖ ≤ ∑' i, a r i := by
  rw [h.exchange p]
  exact (norm_tsum_le_tsum_norm (h.absolute p x)).trans
    ((h.absolute p x).tsum_le_tsum (fun i => h.bound _ p i x) (h.sum _ p))

end KSVacuum.Haar.Forest.Rect.Jets
