import KSVacuum.VarianceRootLabelledComposition
import KSVacuum.VarianceRootLabelledMatrix

/-!
# Spatial Jacobians and linear actions between different sets of coordinates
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

omit [Fintype A] in
theorem grad_evaluation (j k : A) (x : A → ℝ) :
    grad k (fun y : A → ℝ => y j) x = axis k j := by
  change fderiv ℝ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : A => ℝ) j) x (axis k) = _
  rw [ContinuousLinearMap.fderiv]
  rfl

theorem Labelled.projection (G : Hessian.Grid I) (c : A → I) (α : ℝ) (n : ℕ) (j : A)
    (x : A → ℝ) (h : |x j| ≤ 1) :
    Labelled G c α n 1 x (c j) ∅ (fun y => y j) := by
  have z : Labelled G c α 0 1 x (c j) ∅ (fun y => y j) :=
    initial (by fun_prop) h (by simp)
  cases n with
  | zero => exact z
  | succ n =>
    refine assemble z (fun k => ?_)
    rw [show grad k (fun y : A → ℝ => y j) = fun _ => axis k j from funext (grad_evaluation j k)]
    by_cases e : j = k
    · subst j
      refine constant (by simp [axis_at]) ?_
      intro i hi
      have : i = c k := by simpa using hi
      simp [this,axis_at,attenuate_self]
    simp only [axis_at,ite_eq_right e]
    exact zero.enlarge zero_le_one

namespace Positioned

theorem identity (G : Hessian.Grid I) (c : A → I) (α : ℝ) (n : ℕ) :
    Positioned G c c α n 1 0 id :=
  fun j => Labelled.projection G c α n j 0 (by simp)

theorem congr (h : Positioned G c ρ α n B x F) (e : Y =ᶠ[𝓝 x] F) :
    Positioned G c ρ α n B x Y :=
  fun i => (h i).congr (e.mono fun _ he => congrFun he i)

theorem neg (h : Positioned G c ρ α n B x F) :
    Positioned G c ρ α n B x (fun y => - F y) :=
  fun i => (h i).neg

theorem add (h : Positioned G c ρ α n B x F) (d : Positioned G c ρ α n C x Y) :
    Positioned G c ρ α n (B+C) x (fun y => F y + Y y) :=
  fun i => (h i).add (d i)

theorem sub (h : Positioned G c ρ α n B x F) (d : Positioned G c ρ α n C x Y) :
    Positioned G c ρ α n (B+C) x (fun y => F y - Y y) :=
  fun i => (h i).sub (d i)

theorem scale (h : Positioned G c ρ α n B x F) (t : ℝ) :
    Positioned G c ρ α n (|t| * B) x (fun y => t • F y) :=
  fun i => (h i).scale t

end Positioned

def jacobianOn (q : J → A) (F : (A → ℝ) → J → ℝ) (x : A → ℝ) : Mat J :=
  Matrix.of fun i j => grad (q j) (fun y => F y i) x

theorem Positioned.jacobian (q : J → A) (w : ∀ j, c (q j) = ρ j)
    (h : Positioned G c ρ α (n+1) B x F) :
    KernelJet G c ρ α n B x ∅ (jacobianOn q F) := by
  intro i j
  rw [← w j]
  exact (h i).derivative (q j)

variable [Fintype I] [Fintype J]

theorem KernelJet.action (p : 0 < β) (l : β < α) (a : Packed G ρ V D s) (b : 0 ≤ B) (v : 0 ≤ C)
    (h : KernelJet G c ρ α n B x ∅ H)
    (u : ∀ j, Labelled G c α n C x (ρ j) M (fun y => F y j)) (i : J) :
    Labelled G c β n (linkPrice V D (α-β) B C s n) x (ρ i) M
      (fun y => (H y *ᵥ F y) i) := by
  have t := a.attach p l b v (h i) u
  rw [Set.empty_union] at t
  exact t

theorem KernelJet.act (p : 0 < β) (l : β < α) (a : Packed G ρ V D s) (b : 0 ≤ B) (v : 0 ≤ C)
    (h : KernelJet G c ρ α n B x ∅ H) (u : Positioned G c ρ α n C x F) :
    Positioned G c ρ β n (linkPrice V D (α-β) B C s n) x (fun y => H y *ᵥ F y) :=
  fun i => h.action p l a b v u i

theorem KernelJet.compose {U : Type} {τ : U → I} {Q : (J → ℝ) → Mat U}
    (p : 0 < β) (l : β < α) (a : Packed G ρ V D s) (v : 0 ≤ C)
    (h : KernelJet G ρ τ α n B (F x) M Q) (u : Positioned G c ρ α n C x F) :
    KernelJet G c τ β n (chainPrice V D (α-β) B C s n) x M (Q ∘ F) :=
  fun i j => (h i j).compose p l a v u

end KSVacuum.Perturbed.Variance.Roots
