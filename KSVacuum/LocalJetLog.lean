import KSVacuum.LocalJetMarkedTrace

/-!
# Spatial bounds through a prescribed order on the real log determinant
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

def logRate (β : ℝ) := β/8/2/2

def logCost (V β B C : ℝ) (s n : ℕ) := productCost V β C B s n * price V (β/8) s

theorem log_rate (e : 0 < β) : 0 < logRate β := by unfold logRate; positivity

include hV in
theorem log_cost (b : 0 ≤ B) (c : 0 ≤ C) (e : 0 < β) (s n : ℕ) :
    0 ≤ logCost V β B C s n :=
  mul_nonneg (productCost_nonneg e hV c b n) (price_nonneg hV (by positivity) s)

variable [DecidableEq I]

include p geo hV in
theorem log_test {U : Set (I → ℝ)} (a : U ∈ 𝓝 x)
    (h : ∀ z ∈ U, MatrixTest G α (n+1) B z H) (b : 0 ≤ B) (c : 0 ≤ C)
    (d : ∀ z ∈ U, (H z).det ≠ 0) (e : 0 < β) (m : β ≤ α/2)
    (v : MatrixTest G β n C x (fun y => (H y)⁻¹)) :
    Spatial G (logRate β) (n+1) (logCost V β B C s n) x (logD H) := by
  have l (z) (hz : z ∈ U) (i j : I) := (h z hz i j).smooth
  have t := mem_of_mem_nhds a
  apply Spatial.assemble (logD_smooth (d x t) (l x t)) (log_cost hV b c e s n)
  intro k
  have w := (h x t).separate b m p.le k
  have k₀ := v.retain e geo hV k w c b
  exact (k₀.trace (by positivity) geo hV k (productCost_nonneg e hV c b n)).congr
    (logD_germ a l d k)

end KSVacuum.Hessian.Coordinates
