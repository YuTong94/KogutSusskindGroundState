import KSVacuum.RegularUpperClassical

/-!
# Global and square-root-scale upper bounds for the actual assigned action
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas TreeChart TreeChart.Series
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow
variable {N M T d k j : ℕ} {α C b ρ δ γ J K c : ℝ}
  {G : Entries} {F : Coefficient d} {g f : Uneven.AxisMap k} {D : Responses g f c}
  {V : Edge N M T → GroupQ}
variable [NeZero N] [NeZero M] [NeZero T]

def linkBall (N M T : ℕ) (r : ℝ) :=
  {V : Edge N M T → GroupQ | ∀ e, dist (V e) 1 ≤ r}

omit [NeZero N] [NeZero M] [NeZero T] in
theorem linkBall_closed (r : ℝ) : IsClosed (linkBall N M T r) := by
  unfold linkBall
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun e => isClosed_le ((continuous_apply e).dist continuous_const)
    continuous_const

omit [NeZero N] [NeZero M] [NeZero T] in
theorem linkBall_curvature {r : ℝ} (u : 0 ≤ r) (h : V ∈ linkBall N M T r) :
    Curvature V (4*r) := by
  simpa only [zero_add] using (Mesh.trivial N M T).perturb u (W := V) h

omit [NeZero N] [NeZero M] [NeZero T] in
theorem linkBall_of_round {r : ℝ}
    (h : ∀ e, roundDistance (reprQ (V e)) ≤ r) : V ∈ linkBall N M T r := by
  intro e
  have d := (chord_round (repr_unit _)).1.trans (h e)
  rw [← map_one reprQ,← dist_repr] at d
  exact (le_mul_of_one_le_left dist_nonneg (by norm_num)).trans d

variable (p : 0 < α) (z : 0 < b) (u : b ≤ 1) (s : Series.Admissible G α C)
  (q : 0 < γ) (a : Assignment D γ J K)
include p z u s q a

theorem action_upper (V : Edge N M T → GroupQ) :
    |Series.action D G b V| ≤ upperPrice α C γ J * Fintype.card (Vert N M T) / b := by
  have c : Curvature V (4*1) := (full_curvature V).mono (by norm_num)
  have g := classical_upper p s q a zero_le_one le_rfl c
  rw [one_pow,mul_one] at g
  rw [Series.action,upperPrice,add_mul,add_div]
  refine (abs_add_le _ _).trans (add_le_add ?_ ((corrections_bound p z u s V).trans ?_))
  · rw [abs_mul,abs_of_pos (inv_pos.mpr z),div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left g (inv_nonneg.mpr z.le)
  rw [le_div_iff₀ z]
  exact mul_le_of_le_one_right (mul_nonneg (correctionPrice_nonneg ..) (Nat.cast_nonneg _)) u

theorem action_link (h : V ∈ linkBall N M T (√b)) :
    |Series.action D G b V| ≤ upperPrice α C γ J * Fintype.card (Vert N M T) := by
  have g := classical_upper p s q a (sqrt_nonneg b) (sqrt_le_one.mpr u)
    (linkBall_curvature (sqrt_nonneg b) h)
  rw [sq_sqrt z.le] at g
  rw [Series.action,upperPrice,add_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ (corrections_bound p z u s V))
  rw [abs_mul,abs_of_pos (inv_pos.mpr z),inv_mul_le_iff₀ z,mul_comm b]
  exact g

end KSVacuum.Haar.Forest.Rect.Mesh
