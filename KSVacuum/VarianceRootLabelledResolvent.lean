import KSVacuum.VarianceRootLabelledIntegral
import KSVacuum.VarianceRootLabelledInverse
import KSVacuum.LocalJetRoot

/-!
# Mixed resolvents at a single flat Hessian with a fixed exponent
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

/-- A normalized resolvent bound required at just one matrix. -/
structure GreenAt (G : Hessian.Grid I) (ρ : J → I) (α C : ℝ) (Q : Mat J) : Prop where
  price : 0 ≤ C
  definite : Q.PosDef
  entry : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → 1 ≤ u+v → ∀ i j,
    |(pencil Q u v)⁻¹ i j| ≤ C * attenuate G α (ρ i) (ρ j)

/-- A local spectral calculus requires no uniform estimates off the flat field. -/
def PositiveNear (x : A → ℝ) (H : (A → ℝ) → Mat J) :=
  ∀ᶠ y in 𝓝 x, (H y).PosDef ∧ (∀ i j, ContDiffAt ℝ ∞ (fun z => H z i j) y)

namespace GreenAt

theorem reduce {Q : Mat J} (h : GreenAt G ρ α C Q) (l : β ≤ α) : GreenAt G ρ β C Q :=
  ⟨h.price,h.definite,fun u v hu hv d i j => (h.entry u v hu hv d i j).trans
    (mul_le_mul_of_nonneg_left (attenuate_mono G l _ _) h.price)⟩

theorem inverse_bound {Q : Mat J} (h : GreenAt G ρ α C Q) (i j : J) :
    |Q⁻¹ i j| ≤ C * attenuate G α (ρ i) (ρ j) := by
  simpa [pencil] using h.entry 1 0 zero_le_one le_rfl (by simp) i j

variable [Fintype I] (p : 0 < β) (l : β < α) (a : Packed G ρ V D s)
  (b : 0 ≤ B) (g : GreenAt G ρ α C (H x)) (h : KernelJet G c ρ α n B x ∅ H)

include p l a b g h

theorem normalized {u v : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) (hv : v ∈ Set.Icc (0:ℝ) 1)
    (d : 1 ≤ u+v) :
    KernelJet G c ρ β n (inversionPrice V D (α-β) (B+1) C s n) x ∅
      (fun y => (pencil (H y) u v)⁻¹) := by
  have t := h.pencil_test b (u := u) (v := v)
    (by rw [abs_of_nonneg hu.1]; exact hu.2) (by rw [abs_of_nonneg hv.1]; exact hv.2)
  exact t.inverse p l a (by positivity) g.price (pencil_nonsingular g.definite hu.1 hv.1 d)
    (g.entry u v hu.1 hv.1 d)

theorem integrated (e : PositiveNear x H) {u v : ℝ → ℝ}
    (d : Hessian.Path u v) (du : ContDiff ℝ ∞ u) (dv : ContDiff ℝ ∞ v)
    (m : ∀ t ∈ Set.Icc (0:ℝ) 1, u t ≤ 1 ∧ v t ≤ 1) :
    KernelJet G c ρ β n (inversionPrice V D (α-β) (B+1) C s n) x ∅
      (fun y => Hessian.integral (fun t => (pencil (H y) (u t) (v t))⁻¹)) := by
  apply KernelJet.integrate (F := fun y t => (pencil (H y) (u t) (v t))⁻¹)
  · filter_upwards [e] with y hy
    intro t ht i j
    obtain ⟨z,w,r⟩ := d.positive t ht
    apply inverse_entry_smooth (Q := fun z : (A → ℝ) × ℝ => pencil (H z.1) (u z.2) (v z.2))
      _ (pencil_nonsingular hy.1 z w r)
    intro k l
    simp only [pencil,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    exact ((du.contDiffAt.comp (y,t) contDiffAt_snd).mul
      ((hy.2 k l).comp (y,t) contDiffAt_fst)).add
      ((dv.contDiffAt.comp (y,t) contDiffAt_snd).mul contDiffAt_const)
  intro t ht
  obtain ⟨z,w,r⟩ := d.positive t ht
  exact g.normalized p l a b h ⟨z,(m t ht).1⟩ ⟨w,(m t ht).2⟩ r

end GreenAt

end KSVacuum.Perturbed.Variance.Roots
