import KSVacuum.CoverKernelContraction
import KSVacuum.CoverKernelMatchedGradient
import KSVacuum.CoverKernelMatchedInput
import KSVacuum.VarianceRootExteriorCollect

/-!
# One physical correspondence for scalar coordinates and marked roots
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


structure Correspondence (G : Grid I) (H : Grid J) (p : J → I) (q : Y → X)
    (ρ : X → I) (σ : Y → J) (L V D : ℝ) (d : ℕ) : Prop where
  left : G.Growth V d
  right : H.Growth V d
  volume : 0 ≤ V
  scalar : Pairing G H p p id id L
  roots : Pairing G H p q ρ σ L
  first : Occupancy ρ D
  second : Occupancy σ D
  sites : 0 ≤ D

def LocalTest (G : Grid I) (β B : ℝ) (i : I) (f : (I → ℝ) → ℝ) :=
  ∀ x, Test x 4 (attenuate G β i) B f

variable (h : Correspondence G H p q ρ σ L V D d)
include h

theorem Correspondence.separated : Apart p H L := h.scalar.apart

theorem Correspondence.test (a : Y) (u : LocalTest G β B (ρ (q a)) f) :
    LocalTest G β B (p (σ a)) f := by
  have e : attenuate G β (ρ (q a)) = attenuate G β (p (σ a)) := by
    funext i
    have l := G.lip i (p (σ a)) (ρ (q a))
    rw [h.roots.anchor,abs_nonpos_iff,sub_eq_zero] at l
    rw [attenuate_symm,attenuate_symm _ _ (p (σ a)),attenuate,attenuate,l]
  rw [LocalTest,← e]
  exact u

end Compare

end KSVacuum.Hessian.Cover
