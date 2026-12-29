import KSVacuum.VarianceRootLabelledMatrix
import KSVacuum.LocalJetIntegralBounds

/-!
# Retaining all external labels under compact parameter integration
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

theorem Labelled.integrate {U : Set (A → ℝ)} (o : IsOpen U) (a : x ∈ U)
    {F : (A → ℝ) → ℝ → ℝ} (h : Joint U F)
    (v : ∀ t ∈ Set.Icc (0:ℝ) 1, Labelled G c α n B x i M (fun y => F y t)) :
    Labelled G c α n B x i M (fun y => ∫ t in (0:ℝ)..1, F y t) :=
  ⟨Test.integrate o a h fun t ht => (v t ht).test,
    fun _ e => (Test.integrate o a h fun t ht => (v t ht).pin e).bound⟩

/-- Only a neighbourhood of smoothness is needed. The spatial bounds themselves
are checked at a single point, where the flat resolvent estimates apply. -/
theorem KernelJet.integrate {F : (A → ℝ) → ℝ → Mat J}
    (h : ∀ᶠ y in 𝓝 x, ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ i j,
      ContDiffAt ℝ ∞ (fun z : (A → ℝ) × ℝ => F z.1 z.2 i j) (y,t))
    (v : ∀ t ∈ Set.Icc (0:ℝ) 1, KernelJet G c ρ α n B x M (fun y => F y t)) :
    KernelJet G c ρ α n B x M (fun y => Hessian.integral (F y)) := by
  obtain ⟨U,hu,o,a⟩ := _root_.mem_nhds_iff.mp h
  intro i j
  apply Labelled.integrate (F := fun y t => F y t i j) o a
    (fun _ hy _ ht => hu hy _ ht i j)
  exact fun t ht => v t ht i j

variable [DecidableEq J]

theorem KernelJet.unit (G : Hessian.Grid I) (c : A → I) (ρ : J → I) (α : ℝ) (n : ℕ)
    (x : A → ℝ) : KernelJet G c ρ α n 1 x ∅ (fun _ => 1) := by
  intro i j
  by_cases e : i = j
  · subst j
    apply Labelled.constant (by simp)
    intro k hk
    have e : k = ρ i := by simpa using hk
    simp [e,attenuate_self]
  rw [show (fun _ : A → ℝ => (1 : Mat J) i j) = (fun _ => 0) by
    simp only [Matrix.one_apply_ne e]]
  exact Labelled.zero.enlarge zero_le_one

theorem KernelJet.pencil_test {u v : ℝ} (h : KernelJet G c ρ α n B x ∅ H)
    (e : 0 ≤ B) (l : |u| ≤ 1) (m : |v| ≤ 1) :
    KernelJet G c ρ α n (B+1) x ∅ (fun y => pencil (H y) u v) := by
  have t := (h.scale u).add ((unit G c ρ α n x).scale v)
  exact t.enlarge (add_le_add (mul_le_of_le_one_left e l)
    (mul_le_of_le_one_left zero_le_one m))

end KSVacuum.Perturbed.Variance.Roots
