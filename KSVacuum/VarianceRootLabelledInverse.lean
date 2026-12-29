import KSVacuum.VarianceRootLabelledDerivative

/-!
# Inverse jets preserve every strict subexponent of the flat inverse bound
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
variable [Fintype I] [Fintype J]

/-- Reserve one third of the available exponent slack for each multiplication
in the differentiated inverse formula. -/
def inversionPrice (V D δ B C : ℝ) (s : ℕ) : ℕ → ℝ
  | 0 => C
  | n+1 =>
    let R := inversionPrice V D (δ/3) B C s n
    max C (linkPrice V D (δ/3) (linkPrice V D (δ/3) R B s n) R s n)
termination_by n => n

theorem inversion_floor (V D δ B C : ℝ) (s n : ℕ) : C ≤ inversionPrice V D δ B C s n := by
  cases n with
  | zero => rw [inversionPrice]
  | succ n => rw [inversionPrice]; exact le_max_left ..

attribute [local irreducible] linkPrice

theorem KernelJet.inverse [DecidableEq J]
    (p : 0 < β) (l : β < α) (a : Packed G ρ V D s) (b : 0 ≤ B) (v : 0 ≤ C)
    (h : KernelJet G c ρ α n B x ∅ H) (d : (H x).det ≠ 0)
    (e : ∀ i j, |(H x)⁻¹ i j| ≤ C*attenuate G α (ρ i) (ρ j)) :
    KernelJet G c ρ β n (inversionPrice V D (α-β) B C s n) x ∅ (fun y => (H y)⁻¹) := by
  have z : KernelJet G c ρ α 0 C x ∅ (fun y => (H y)⁻¹) :=
    initial (p.trans l).le v (inverse_entry_smooth h.smooth d) e
  induction n generalizing β with
  | zero =>
    rw [inversionPrice]
    exact z.reduce l.le
  | succ n ih =>
    let γ := β + 2*((α-β)/3)
    let θ := β + (α-β)/3
    have k : β < θ := by unfold θ; linarith
    have m : θ < γ := by unfold θ γ; linarith
    have r : γ < α := by unfold γ; linarith
    have w := v.trans (inversion_floor V D ((α-β)/3) B C s n)
    have g : KernelJet G c ρ γ n (inversionPrice V D ((α-β)/3) B C s n) x ∅
        (fun y => (H y)⁻¹) := by
      rw [show (α-β)/3 = α-γ by unfold γ; ring]
      exact ih ((p.trans k).trans m) r (h.shrink (Nat.le_succ n))
    refine KernelJet.assemble ((z.reduce l.le).enlarge (inversion_floor ..)) ?_
    intro j
    have u := g.product (p.trans k) m a w b ((h.derivative j).reduce r.le)
    have t := u.product p k a (a.link_nonneg (sub_pos.mpr m) w b n) w (g.reduce m.le)
    rw [show γ-θ = (α-β)/3 by unfold γ θ; ring,
      show θ-β = (α-β)/3 by unfold θ; ring,Set.empty_union,Set.union_empty] at t
    rw [inversionPrice]
    exact (t.neg.congr (partialMatrix_inverse h.smooth d j)).enlarge (le_max_right ..)

end KSVacuum.Perturbed.Variance.Roots
