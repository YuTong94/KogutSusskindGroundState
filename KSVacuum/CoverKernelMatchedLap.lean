import KSVacuum.CoverKernelCorrespondence

/-!
# The Gaussian Laplacian preserves exponential comparison on a smaller scalar ball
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

open Perturbed.Variance.Roots
variable [Fintype X] [Fintype Y]

variable (h : Correspondence G H p q ρ σ L V D d)
    (a : 0 < α) (b : 0 < β) (t : α ≤ β)
    (r : 0 < R) (s : 0 ≤ B) (c : 0 ≤ C)


def lapPrice (V β B C R : ℝ) (d : ℕ) :=
  sumPrice B (slopeCost B (slopeCost B C R) (R/2)) (price V β d)

theorem sumPrice_nonneg (s : 0 ≤ B) (c : 0 ≤ C) (v : 0 ≤ D) : 0 ≤ sumPrice B C D := by
  unfold sumPrice
  positivity

include h b r s c in
theorem Correspondence.lap_nonneg : 0 ≤ lapPrice V β B C R d :=
  sumPrice_nonneg s (slope_nonneg s (slope_nonneg s c r) (half_pos r))
    (price_nonneg h.volume b d)

include h a b t r s c

theorem Correspondence.trace (u : LocalTest G β B (p j) f) (v : LocalTest H β B j g)
    (m : Similar H p j L R α C f g) :
    Similar H p j L (R/2/2) (α/2/2/2) (lapPrice V β B C R d) (lap f) (lap g) := by
  intro S z e x y l
  refine h.scalar.contract j (fun i => grad i (grad i f) x) (fun i => grad i (grad i g) y)
    b.le (by linarith only [a,t] : α/2/2 ≤ β) z e s
    (slope_nonneg s (slope_nonneg s c r) (half_pos r))
    (h.left.shell h.volume b _) (h.right.shell h.volume b _) ?_ ?_ ?_
  · exact fun i => (((u x).charged i).derivative i).value
  · exact fun i => (((v y).charged i).derivative i).value
  intro i hi
  exact m.second h.separated r a.le c z e hi
    (fun z => (u z).plain.mono (by norm_num)) (fun z => (v z).plain.mono (by norm_num)) l

end Compare

end KSVacuum.Hessian.Cover
