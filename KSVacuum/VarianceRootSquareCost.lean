import KSVacuum.VarianceRootPencilCost

/-!
# Parameter derivatives of the square root and logarithm
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Perturbed.Variance.Roots

open Hessian Hessian.Coordinates
variable {E F H Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {z : E} {n r : ℕ}
  {u v : E → F} {p : E → H} {f g : E → ℝ}
  {K L M : ℕ → ℝ} {A B C D : ℝ}
open Matrix
open scoped MatrixOrder
variable {I : Type} [Fintype I] {Q P : E → Mat I} {S : Set E}
variable [DecidableEq I] {G : Hessian.Grid I} {V α c U : ℝ} {k : ℕ}
  (geo : G.Growth V k) (v₀ : 0 ≤ V) (q : Localized G α c U (Q z))
  (s : IsOpen S) (e : z ∈ S) (h : ∀ y ∈ S, ContDiffAt ℝ ∞ (fun y => linear (Q y)) y)
  (u₀ : ∀ y ∈ S, (Q y).PosDef) (a : Costed K z (fun y => linear (Q y)))


def opSquareCost (K : ℕ → ℝ) (V α c U : ℝ) (k : ℕ) :=
  mixedProduct K (fun n => |2/π| *
    (resolventCost K V α c U k n + resolventCost K V α c U k n))

def opLogCost (K : ℕ → ℝ) (V α c U : ℝ) (k : ℕ) :=
  mixedProduct (fun n => K n + 1) (resolventCost K V α c U k)

include geo v₀ q s e h u₀ a

theorem op_square_cost :
    Costed (opSquareCost K V α c U k) z (fun y => linear (CFC.sqrt (Q y))) := by
  have f := op_path_cost geo v₀ q s e h u₀ a first_path (by fun_prop) (by fun_prop)
    (fun t ht => ⟨le_rfl,pow_le_one₀ ht.1 ht.2⟩)
  have g := op_path_cost geo v₀ q s e h u₀ a second_path (by fun_prop) (by fun_prop)
    (fun t ht => ⟨pow_le_one₀ ht.1 ht.2,le_rfl⟩)
  apply (a.compose ((f.add g).smul (2/π) le_rfl)).replace
  filter_upwards [s.mem_nhds e] with y hy
  have p := u₀ y hy
  rw [root_product p,root_expansion p,Hessian.first,Hessian.second,first_path.eval p,
    second_path.eval p,op_mul,op_scale,op_add]

theorem op_log_cost :
    Costed (opLogCost K V α c U k) z (fun y => linear (cfc log (Q y))) := by
  have f := op_path_cost geo v₀ q s e h u₀ a Hessian.segment (by fun_prop) (by fun_prop)
    (fun t ht => ⟨ht.2,sub_le_self _ ht.1⟩)
  apply ((a.sub (Costed.constant _ op_one)).compose f).replace
  filter_upwards [s.mem_nhds e] with y hy
  have p := u₀ y hy
  rw [log_product p,Hessian.segment.eval p,op_mul,← linear_sub]

end KSVacuum.Perturbed.Variance.Roots
