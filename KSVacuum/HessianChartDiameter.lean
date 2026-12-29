import KSVacuum.HessianChartEntry
import KSVacuum.HessianShell

/-!
# Diameter of retained labels and derivatives of finite sums
-/

noncomputable section
open Filter Topology
open scoped ContDiff Classical
namespace KSVacuum.Hessian.Coordinates

open Finset Cube.Matrix
variable {I : Type} [Fintype I] {f : (I → ℝ) → ℝ} {x : I → ℝ}
variable {r : ℕ} (G : Grid I) (j : Fin r → I)

def diameter := univ.sup (fun a : Fin r × Fin r => G.dist (j a.1) (j a.2))

omit [Fintype I] in
theorem within (a b : Fin r) : G.dist (j a) (j b) ≤ diameter G j :=
  Finset.le_sup (f := fun z : Fin r × Fin r => G.dist (j z.1) (j z.2)) (mem_univ (a,b))

omit [Fintype I] in
theorem diameter_le {k : ℕ} (h : ∀ a b, G.dist (j a) (j b) ≤ k) : diameter G j ≤ k :=
  Finset.sup_le fun z _ => h z.1 z.2

theorem entry_sum {A : Type} (S : Finset A) {F : A → (I → ℝ) → ℝ}
    (h : ∀ i ∈ S, ContDiffAt ℝ r (F i) x) :
    entry (∑ i ∈ S, F i) x j = ∑ i ∈ S, entry (F i) x j := by
  simp only [entry,iteratedFDeriv_sum_apply h,_root_.sum_apply]

theorem entry_total {A : Type} [Fintype A] {F : A → (I → ℝ) → ℝ}
    (h : ∀ i, ContDiffAt ℝ r (F i) x) :
    entry (fun y => ∑ i, F i y) x j = ∑ i, entry (F i) x j := by
  simpa only [← Finset.sum_apply] using entry_sum j univ (fun i _ => h i)

end KSVacuum.Hessian.Coordinates
