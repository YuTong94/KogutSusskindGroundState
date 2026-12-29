import KSVacuum.CoverKernelAligned
import KSVacuum.CoverKernelMatchedSlope

/-!
# Matched derivatives of a rooted scalar through the second order
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Hessian.Cover

namespace Compare
variable {I J X Y : Type}
    {G : Grid I} {H : Grid J} {p : J → I} {q : Y → X}
    {ρ : X → I} {σ : Y → J} {L S M R α β B C D V E : ℝ}
    {i : I} {j : J} {d : ℕ}

open Coordinates Perturbed.Variance
variable [Fintype I] [Fintype J]
    {f : (I → ℝ) → ℝ} {g : (J → ℝ) → ℝ}
    {x : I → ℝ} {y : J → ℝ}


theorem slope_nonneg (b : 0 ≤ B) (c : 0 ≤ C) (r : 0 < R) :
    0 ≤ slopeCost B C R :=
  nextCost_nonneg c (mul_nonneg zero_le_two b) (half_pos r)

variable (m : Similar H p j L R α C f g) (l : Apart p H L)
    (r : 0 < R) (a : 0 ≤ α) (c : 0 ≤ C)
    (s : 0 ≤ S) (e : 2*S ≤ L) {k : J} (h : H.d j k < S)
include m l r a c s e h

theorem Similar.gradient (u : ∀ z, Test z 2 (fun _ => 1) B f)
    (v : ∀ z, Test z 2 (fun _ => 1) B g)
    (b : Aligned H p j S (R/2) x y) :
    |grad (p k) f x - grad k g y| ≤ slopeCost B C R * exp (-(α/2)*S) :=
  probe_compare u v r s a c (fun _ t => m _ s e _ _ (b.probed l e h t))

theorem Similar.second (u : ∀ z, Test z 3 (fun _ => 1) B f)
    (v : ∀ z, Test z 3 (fun _ => 1) B g)
    (b : Aligned H p j S (R/2/2) x y) :
    |grad (p k) (grad (p k) f) x - grad k (grad k g) y| ≤
      slopeCost B (slopeCost B C R) (R/2) * exp (-(α/2/2)*S) := by
  refine probe_compare (fun z => (u z).derivative (p k)) (fun z => (v z).derivative k)
    (half_pos r) s (div_nonneg a zero_le_two) ?_ ?_
  · exact slope_nonneg (u x).pos c r
  intro t ht
  exact m.gradient l r a c s e h (fun z => (u z).mono (by norm_num))
    (fun z => (v z).mono (by norm_num)) (b.probed l e h ht)

end Compare

end KSVacuum.Hessian.Cover
