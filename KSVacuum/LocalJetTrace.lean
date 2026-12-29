import KSVacuum.LocalJetAlgebra

/-!
# Closing two derivative indices or joining two inputs with only one volume factor

These scalar estimates start the variance recursion. They use only the algebra of spatial
derivatives, so the recursion can also serve as an input to the later matrix estimates.
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Hessian.Coordinates

open Perturbed.Variance
variable {I : Type} [Fintype I] {x : I → ℝ} {n r s : ℕ}
  {f g : (I → ℝ) → ℝ} {B C A V α β : ℝ} {w : I → ℝ}
  {G : Grid I}
variable {F : I → (I → ℝ) → ℝ} (geo : G.Growth V s) (hV : 0 ≤ V)
  (p : 0 < α) (b : 0 ≤ B) (a : ∀ i, Test x n (attenuate G α i) B (F i))

namespace Spatial

theorem trace_value (h : Spatial G α (n+2) B x f) :
    |lap f x| ≤ Fintype.card I * B :=
  Test.sum_value (F := fun i => grad i (grad i f))
    fun i => (h.anchored (r := n+1) le_rfl i).derivative i

theorem join_value (h : Spatial G α n B x f) (k : Spatial G α r C x g)
    (u : 1 ≤ n) (v : 1 ≤ r) :
    |join f g x| ≤ Fintype.card I * (B*C) := by
  apply (abs_sum_le_sum_abs _ _).trans
  rw [← card_univ,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro i _
  rw [abs_mul]
  exact mul_le_mul (h.axis_bound u i) (k.axis_bound v i) (abs_nonneg _) h.pos

include geo hV p

theorem trace (h : Spatial G α (n+2) B x f) :
    Spatial G (α/4) n (B*price V α s) x (lap f) :=
  Test.collect (F := fun i => grad i (grad i f)) geo hV p h.pos
    fun i => (h.anchored (r := n+1) le_rfl i).derivative i

theorem pair (h : Spatial G α (n+1) B x f) (k : Spatial G α (n+1) C x g) :
    Spatial G (α/4) n (2^n*B*C*price V α s) x (join f g) :=
  Test.collect (F := fun i y => grad i f y * grad i g y) geo hV p
    (mul_nonneg (mul_nonneg (by positivity) h.pos) k.pos)
    fun i => (h.anchored (r := n) le_rfl i).product (k.anchored le_rfl i)

end Spatial

end KSVacuum.Hessian.Coordinates
