import KSVacuum.CoverKernelMatchedAxis

/-!
# Aligned patches of scalar arrays and stability of agreement under coordinate variations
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


structure Aligned (H : Grid J) (p : J → I) (j : J) (S R : ℝ)
    (x : I → ℝ) (y : J → ℝ) : Prop where
  small : ‖x‖ ≤ R
  large : ‖y‖ ≤ R
  same : ∀ k, H.d j k < S → x (p k) = y k

theorem Aligned.weaken (h : Aligned H p j S R x y) (e : R ≤ M) : Aligned H p j S M x y :=
  ⟨h.small.trans e,h.large.trans e,h.same⟩

theorem Aligned.move (h : Aligned H p j S R x y) {k : J} (e : H.d j k + M ≤ S) :
    Aligned H p k M R x y := by
  refine ⟨h.small,h.large,fun a u => h.same a ?_⟩
  exact (H.tri j k a).trans_lt ((add_lt_add_right u _).trans_le e)

theorem Aligned.probed (h : Aligned H p j S (R/2) x y) (a : Apart p H L)
    (s : 2*S ≤ L) {k : J} (u : H.d j k < S) {t : ℝ} (e : ‖t‖ ≤ R/2) :
    Aligned H p j S R (probe x (p k) t) (probe y k t) := by
  refine ⟨probe_small h.small _ e,probe_small h.large _ e,?_⟩
  intro l v
  have b : p l = p k ↔ l = k := by
    refine ⟨fun r => ?_,congrArg p⟩
    by_contra d
    have z := (a k l r d).trans (H.tri k j l)
    rw [H.flip k j] at z
    linarith only [s,u,v,z]
  simp only [probe,Pi.add_apply,Pi.smul_apply,axis_at,h.same l v,b]

def Similar (H : Grid J) (p : J → I) (j : J) (L R α C : ℝ)
    (f : (I → ℝ) → ℝ) (g : (J → ℝ) → ℝ) :=
  ∀ S, 0 ≤ S → 2*S ≤ L → ∀ x y, Aligned H p j S R x y →
    |f x - g y| ≤ C * exp (-α*S)

end Compare

end KSVacuum.Hessian.Cover
