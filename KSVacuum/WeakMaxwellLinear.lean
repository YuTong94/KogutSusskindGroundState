import KSVacuum.WeakMaxwellBounded
import KSVacuum.WeakMaxwellTransport

/-!
# Tree cancellation for the signed angular sums on the twisted cover
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.TreeChart.Twisted

open Weak Weak.TerminalChart Oscillator.Colour
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow
variable {L n : ℕ} [NeZero n] (hl : 0 < L) (Ω : GroupQ) (z : Coordinates.Space hl (Fin n))
variable {k X Y : ℕ} {g f : Uneven.AxisMap k} {c γ J K B β : ℝ} {D : Responses g f c}
variable (v : Energy.Lattice) (a : Fin 3)

def treeScalar (u : Energy.Lattice) : ℂ :=
  coord a (branch (letter hl Ω z) v u).sum

def routeData (read : List ℍ → ℍ) (e : Index) : ℂ :=
  coord a (read (route (letter hl Ω z) v e))

theorem route_linear :
    routeData hl Ω z v a List.sum = data hl Ω z a - gradient (treeScalar hl Ω z v a) := by
  funext j
  simp only [routeData,route,treeScalar,data,Energy.Flow.gradient,Pi.sub_apply,
    List.sum_append,List.sum_singleton,reverse_sum,map_add,map_neg,Complex.ofReal_add,
    Complex.ofReal_neg]
  ring

theorem tree_growth : PolynomialGrowth (treeScalar hl Ω z v a) := by
  refine ⟨1,3 * (1+(steps v:ℝ))*‖z‖,by positivity,fun u => ?_⟩
  rw [treeScalar,Complex.norm_real,pow_one]
  refine (coord_bound _ _).trans ?_
  have s : skew (branch (letter hl Ω z) v u) :=
    branch_all _ u v (P := fun q => q.re = 0) (letter_skew hl Ω z) (fun _ b => by simp [b])
  have t : ∀ q ∈ branch (letter hl Ω z) v u, ‖q‖ ≤ ‖z‖ :=
    branch_all _ u v (P := fun q => ‖q‖ ≤ ‖z‖) (letter_le hl Ω z)
      (fun _ w => (norm_neg _).trans_le w)
  have b := (word_log s t).2.1
  rw [branch_length] at b
  have p : (TreeChart.length (displace v u):ℝ) ≤ 3 * ((steps v:ℝ)+steps u) := by
    exact_mod_cast (show TreeChart.length (displace v u) ≤ 3*(steps v + steps u) by
      change (u.2.1-v.2.1).natAbs+(u.2.2-v.2.2).natAbs+(u.1-v.1).natAbs ≤ _
      unfold steps
      omega)
  refine b.trans ?_
  rw [mul_right_comm _ ‖z‖]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (steps v)) (Nat.cast_nonneg (α := ℝ) (steps u))]

theorem route_value (h : Assignment D γ J K) (p : 0 < γ) :
    D.value v (routeData hl Ω z v a List.sum) = D.value v (data hl Ω z a) := by
  rw [route_linear]
  exact h.tree_value p (data_bounded ..) (tree_growth ..) v

end KSVacuum.Haar.Forest.Rect.TreeChart.Twisted
