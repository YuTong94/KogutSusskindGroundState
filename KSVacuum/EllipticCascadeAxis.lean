import KSVacuum.EllipticCascade

/-!
# Composition of the nodal and longitudinal weights on the integer cover
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open MeasureTheory Filter LinearMap
open scoped InnerProductSpace ComplexConjugate
variable {k N r l : ℕ} [NeZero N] {Q U : Slice N} {c t R : ℝ} {i : Fin 3}
variable {m p : ℕ} [NeZero m] [NeZero l] {g f : AxisMap k} {u v : AxisMap r}
  {a b : AxisMap p}
variable (h : Cascade g u a) (d : Cascade f v b)

namespace Cascade

theorem average {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
    (σ : I × J ≃ L) (F : L → ℝ) :
    avg F = avg (fun i => avg (fun j => F (σ (i,j)))) := by
  simp only [avg,smul_eq_mul]
  rw [← Fintype.card_congr σ,← σ.sum_comp F,Fintype.card_prod,Fintype.sum_prod_type,
    Nat.cast_mul,mul_inv,← Finset.mul_sum,mul_assoc]

include h in
theorem node (U : ℤ → ℝ) : g.M U = a.M (u.M U) := by
  obtain ⟨σ,s⟩ := h.draws
  funext j
  rw [AxisMap.M,average σ]
  simp only [s,AxisMap.M]

theorem primitive_L (g : AxisMap k) (U : ℤ → ℝ) (j : ℤ) :
    g.L U j = (k:ℝ)⁻¹ * delta (g.M (primitive U)) j := by
  rw [AxisMap.L,avg_scale,delta,AxisMap.M,AxisMap.M,← avg_sub]
  exact congrArg ((k:ℝ)⁻¹ * ·) (congrArg avg (funext fun x =>
    segment_primitive U (g.ordered j x).le))

theorem scale_L (g : AxisMap k) (U : ℤ → ℝ) (c : ℝ) (j : ℤ) :
    g.L (fun i => c*U i) j = c * g.L U j := by
  simp only [AxisMap.L,segment,← mul_sum,mul_left_comm _ c,avg_scale]

include h in
theorem edge (U : ℤ → ℝ) : g.L U = a.L (u.L U) := by
  have e : u.L U = fun i => (r:ℝ)⁻¹ * delta (u.M (primitive U)) i :=
    funext (primitive_L u U)
  funext j
  rw [primitive_L,h.node,e,scale_L,primitive_L a,h.units,Nat.cast_mul,mul_inv,mul_assoc]
  have b := a.gradient (u.M (primitive U))
  have q : (p:ℝ) ≠ 0 := by have := a.large; positivity
  have s := congrFun b j
  rw [scale_L,primitive_L] at s
  rw [← mul_assoc,mul_inv_cancel₀ q,one_mul] at s
  rw [s]

include h in
theorem sample (e : Bool) (U : ℤ → ℝ) : g.sample e U = a.sample e (u.sample e U) := by
  cases e
  · exact h.node U
  exact h.edge U

omit [NeZero N] [NeZero l] in
theorem edge_period (x : u.Repeats l N) (U : ZMod N → ℝ) :
    Function.Periodic (u.L (cycle U)) (l:ℤ) := by
  intro j
  rw [AxisMap.L,AxisMap.L,add_right_comm j (l:ℤ)]
  apply congrArg avg
  funext y
  rw [x.sample,x.sample,segment,segment,add_sub_add_right_eq_sub]
  apply congrArg ((r:ℝ)⁻¹ * ·)
  exact sum_congr rfl fun i _ => by rw [add_right_comm _ (N:ℤ),cycle_period U _]

omit [NeZero N] in
theorem cover (x : u.Repeats l N) (e : Bool) (U : ZMod N → ℝ) :
    cycle (u.read e N l U) = u.sample e (cycle U) := by
  cases e
  · exact x.cover_M U
  funext i
  exact reduce_cycle (edge_period x U) i

include h in
omit [NeZero N] [NeZero m] in
theorem read (x : u.Repeats l N) (e : Bool) (U : ZMod N → ℝ) :
    g.read e N m U = a.read e l m (u.read e N l U) := by
  funext j
  change g.sample e (cycle U) j.val = a.sample e (cycle _) j.val
  rw [cover x,h.sample]

end Cascade

end KSVacuum.Uneven.Slab.Elliptic
