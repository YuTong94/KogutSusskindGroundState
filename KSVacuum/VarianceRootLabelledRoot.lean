import KSVacuum.VarianceRootLabelledResolvent
import KSVacuum.VarianceRootSpectral

/-!
# Positive square root and logarithm with arbitrary strict exponent margin
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Perturbed.Variance.Roots

open Hessian Hessian.Coordinates
variable {I A J : Type} [Fintype A]
  {G : Hessian.Grid I} {c : A → I} {i j k : I} {M N T : Set I} {x : A → ℝ}
  {α β γ B C D V L : ℝ} {s n r : ℕ}
variable {ρ : J → I} {H K : (A → ℝ) → Mat J}
open scoped MatrixOrder
variable [Fintype J] [DecidableEq J]
variable [Fintype I] (p : 0 < β) (l : β < α) (a : Packed G ρ V D s)
  (b : 0 ≤ B) (g : GreenAt G ρ α C (H x)) (h : KernelJet G c ρ α n B x ∅ H)
  (e : PositiveNear x H)

def greenRootPrice (V D δ B C : ℝ) (s n : ℕ) :=
  |2/π| * (inversionPrice V D δ (B+1) C s n + inversionPrice V D δ (B+1) C s n)

def greenSquarePrice (V D δ B C : ℝ) (s n : ℕ) :=
  linkPrice V D (δ/2) B (greenRootPrice V D (δ/2) B C s n) s n

def greenLogPrice (V D δ B C : ℝ) (s n : ℕ) :=
  linkPrice V D (δ/2) (B+1) (inversionPrice V D (δ/2) (B+1) C s n) s n

theorem greenRoot_nonneg (m : 0 ≤ C) (V D δ B : ℝ) (s n : ℕ) :
    0 ≤ greenRootPrice V D δ B C s n := by
  have := m.trans (inversion_floor V D δ (B+1) C s n)
  unfold greenRootPrice
  positivity

omit [DecidableEq J] in
include a b in
theorem Packed.greenSquare_nonneg (m : 0 ≤ C) {δ : ℝ} (k : 0 < δ) (n : ℕ) :
    0 ≤ greenSquarePrice V D δ B C s n :=
  a.link_nonneg (half_pos k) b (greenRoot_nonneg m ..) n

omit [DecidableEq J] in
include a b in
theorem Packed.greenLog_nonneg (m : 0 ≤ C) {δ : ℝ} (k : 0 < δ) (n : ℕ) :
    0 ≤ greenLogPrice V D δ B C s n :=
  a.link_nonneg (half_pos k) (add_nonneg b zero_le_one) (m.trans (inversion_floor ..)) n

namespace GreenAt
include p l a b g h e

theorem inverse_root :
    KernelJet G c ρ β n (greenRootPrice V D (α-β) B C s n) x ∅
      (fun y => (CFC.sqrt (H y))⁻¹) := by
  have t := g.integrated p l a b h e first_path (by fun_prop) (by fun_prop)
    (fun _ hu => ⟨le_rfl,pow_le_one₀ hu.1 hu.2⟩)
  have d := g.integrated p l a b h e second_path (by fun_prop) (by fun_prop)
    (fun _ hu => ⟨pow_le_one₀ hu.1 hu.2,le_rfl⟩)
  apply ((t.add d).scale (2/π)).congr
  filter_upwards [e] with y hy
  rw [root_expansion hy.1,first,second,first_path.eval hy.1,second_path.eval hy.1]

theorem square_root :
    KernelJet G c ρ β n (greenSquarePrice V D (α-β) B C s n) x ∅
      (fun y => CFC.sqrt (H y)) := by
  let γ := β + (α-β)/2
  have k : β < γ := by unfold γ; linarith
  have m : γ < α := by unfold γ; linarith
  have t := g.inverse_root (p.trans k) m a b h e
  have u := (h.reduce m.le).product p k a b (greenRoot_nonneg g.price ..) t
  rw [Set.empty_union,show γ-β = (α-β)/2 by unfold γ; ring,
    show α-γ = (α-β)/2 by unfold γ; ring] at u
  apply u.congr
  filter_upwards [e] with y hy using root_product hy.1

theorem logarithm :
    KernelJet G c ρ β n (greenLogPrice V D (α-β) B C s n) x ∅
      (fun y => cfc log (H y)) := by
  let γ := β + (α-β)/2
  have k : β < γ := by unfold γ; linarith
  have m : γ < α := by unfold γ; linarith
  have t := g.integrated (p.trans k) m a b h e Hessian.segment (by fun_prop) (by fun_prop)
    (fun _ hu => ⟨hu.2,sub_le_self _ hu.1⟩)
  have d := (h.sub (KernelJet.unit G c ρ α n x)).reduce m.le
  have u := d.product p k a (add_nonneg b zero_le_one) (g.price.trans (inversion_floor ..)) t
  rw [Set.empty_union,show γ-β = (α-β)/2 by unfold γ; ring,
    show α-γ = (α-β)/2 by unfold γ; ring] at u
  apply u.congr
  filter_upwards [e] with y hy
  rw [log_product hy.1,Hessian.segment.eval hy.1]

end GreenAt

end KSVacuum.Perturbed.Variance.Roots
