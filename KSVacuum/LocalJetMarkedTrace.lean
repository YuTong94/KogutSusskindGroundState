import KSVacuum.LocalJetJacobi

/-!
# Taking a trace with one fixed spatial derivative label
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Hessian.Coordinates

open Perturbed.Variance
variable {I : Type} [Fintype I] {x : I → ℝ} {n r s : ℕ}
  {f g : (I → ℝ) → ℝ} {B C A V α β : ℝ} {w : I → ℝ}
  {G : Grid I}
variable {i j : I} (p : 0 < α) {F : (I → ℝ) → I → ℝ}
  (geo : G.Growth V s) (hV : 0 ≤ V)
variable {H K : (I → ℝ) → Mat I} {u v : I → ℝ}

include p geo hV

theorem trace_price (k : I) (b : 0 ≤ B) :
    (∑ i, B*attenuate G α i k*attenuate G α i i * exp (α/2*G.d k i)) ≤
      B * price V α s := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (geo.shell hV p k) b)
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [attenuate_self,mul_one,mul_assoc,attenuate_symm,attenuate,← exp_add]
  exact le_of_eq (by congr 2; ring)

theorem MarkedMatrix.trace (k : I)
    (a : MarkedMatrix G α n (fun i => attenuate G α i k) B x H) (b : 0 ≤ B) :
    Test x n (attenuate G (α/2) k) (B*price V α s) (fun y => (H y).trace) := by
  simp only [Matrix.trace,Matrix.diag_apply]
  apply Test.total _ (trace_price p geo hV k b)
  intro i
  exact ((a i i).weaken (half_le_self p.le) le_rfl le_rfl).move (half_pos p).le k

variable [DecidableEq I]
omit p geo hV in
theorem logD_germ {U : Set (I → ℝ)} (a : U ∈ 𝓝 x)
    (h : ∀ z ∈ U, ∀ i j, ContDiffAt ℝ ∞ (fun y => H y i j) z)
    (d : ∀ z ∈ U, (H z).det ≠ 0) (k : I) :
    grad k (logD H) =ᶠ[𝓝 x] fun y => ((H y)⁻¹ * matrixGrad k H y).trace := by
  filter_upwards [a] with y hy
  exact logD_grad (d y hy) (h y hy) k

end KSVacuum.Hessian.Coordinates
