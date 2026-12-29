import KSVacuum.VarianceRootLabelledEquation
import KSVacuum.VarianceRootLabelledInverse

/-!
# Bounds on a differentiated implicit equation before substitution
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Perturbed.Variance.Roots

open Hessian Hessian.Coordinates
variable {I A J : Type} [Fintype A]
  {G : Hessian.Grid I} {c : A → I} {i j k : I} {M N T : Set I} {x : A → ℝ}
  {α β γ B C D V L : ℝ} {s n r : ℕ} {f g : (A → ℝ) → ℝ}
variable {ρ : J → I} {H K : (A → ℝ) → Mat J}
variable {F Y : (A → ℝ) → J → ℝ}
open Matrix
variable [Fintype J] {Q : ((J ⊕ A) → ℝ) → J → ℝ}
variable [DecidableEq J] [Fintype I] (p : 0 < β) (l : β < α)
    (a : Packed G ρ V D s) (t : Packed G c V L s) (b : 0 ≤ B) (v : 0 ≤ C)
    (d : (jacobianOn Sum.inl Q 0).det ≠ 0)
    (q : ∀ i j, |(jacobianOn Sum.inl Q 0)⁻¹ i j| ≤ C*attenuate G α (ρ i) (ρ j))

def slopePrice (V D δ B C : ℝ) (s n : ℕ) :=
  linkPrice V D (δ/2) (inversionPrice V D (δ/2) B C s n) B s n

omit [DecidableEq J] in
include a b v in
theorem Packed.slope_nonneg {δ : ℝ} (r : 0 < δ) (n : ℕ) : 0 ≤ slopePrice V D δ B C s n :=
  a.link_nonneg (half_pos r) (v.trans (inversion_floor ..)) b n

include p l a b v d q

theorem Positioned.slope (h : Positioned G (Sum.elim ρ c) ρ α (n+1) B 0 Q) (i : J) (k : A) :
    Labelled G (Sum.elim ρ c) β n (slopePrice V D (α-β) B C s n) 0 (ρ i)
      (insert (c k) ∅)
      (fun y => - ((jacobianOn Sum.inl Q y)⁻¹ *ᵥ vectorPartial (Sum.inr k : J ⊕ A) Q y) i) := by
  let γ := β + (α-β)/2
  have r : β < γ := by unfold γ; linarith
  have m : γ < α := by unfold γ; linarith
  have j := h.jacobian Sum.inl (fun _ => rfl)
  have u := j.inverse (p.trans r) m a b v d q
  have e := u.action p r a (v.trans (inversion_floor ..)) b
    (F := vectorPartial (Sum.inr k : J ⊕ A) Q) (M := insert (c k) ∅)
    (fun j => ((h j).derivative (Sum.inr k : J ⊕ A)).reduce m.le) i
  rw [show γ-β = (α-β)/2 by unfold γ; ring,
    show α-γ = (α-β)/2 by unfold γ; ring] at e
  exact e.neg

end KSVacuum.Perturbed.Variance.Roots
