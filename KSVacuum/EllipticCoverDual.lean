import KSVacuum.EllipticCoverMatrix

/-!
# Dominated convergence for the spatial transpose of the actual stencil
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open MeasureTheory Filter LinearMap
open scoped InnerProductSpace ComplexConjugate Topology
variable {n b d k N m L : ℕ} {i j : ℤ}
namespace Exhaustion

open Fin.CommRing
variable {B c α R : ℝ} {z x y t : ℤ} {a i₀ : Fin 3} {σ : ℕ → ℕ}
variable [NeZero b] (s r : Pattern n) (hb : 0 < b) (hc : 0 < c) (e : scale c ≤ B) (a : Fin 3)
variable {D : Pair} (q : Tendsto σ atTop atTop)
  (h : Tendsto (sequence s r hb hc e a ∘ σ) atTop (𝓝 D))
  (s₀ : s.p 0 = 0) (r₀ : r.p 0 = 0)

def twin (g f : AxisMap k) (W : Coeff) (v : Index) (z : Point) :=
  entry g f v.2.1 v.2.2 z * W (v.1,v.2.1,z)

def pull (g f : AxisMap k) (W : Coeff) : Coeff := fun v => ∑' z, twin g f W v z

def dualTerm (v : Index) (d : ℕ) (p : Site (width d)) :=
  paddedEntry s r hb v.2.1 v.2.2 d p *
    (columnResponse (regular s hb d) (regular r hb d) hc e
      (origin (width d) a) 0 (-(v.1:Fin (width d)))).2.1 (v.2.1,p)

theorem repeated_dual (v : Index) (d : ℕ) :
    elastic (b*n) c (potential (sequence s r hb hc e a d)) v =
      -(∑' z, truncate (dualTerm s r hb hc e a v d) z) := by
  rw [sequence,finite_equation,repeatField,force_at,truncate_sum]
  rfl

theorem dualTerm_bound (v : Index) (d : ℕ) (z : Point) :
    ‖truncate (dualTerm s r hb hc e a v d) z‖ ≤ jointBound B * boxWeight (jointExponent B) z := by
  unfold truncate
  split
  next u =>
    rw [dualTerm,norm_mul]
    have l := link_bound (regular s hb d) (regular r hb d) hc e
      (origin (width d) a) (v.2.1,reduce (width d) z) 0 (-(v.1:Fin (width d)))
    refine (mul_le_of_le_one_left (norm_nonneg _) (padded_bound ..)).trans (l.trans ?_)
    apply mul_le_mul_of_nonneg_left _ (joint_nonneg _)
    simp only [travel,origin,rep_radius,u,boxWeight,exp_le_exp,neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Nat.cast_nonneg _))
      (joint_positive ((scale_pos hc).trans_le e)).le
  rw [norm_zero]
  exact mul_nonneg (joint_nonneg B) (exp_pos _).le

include q h

theorem dualTerm_limit (v : Index) (z : Point) :
    Tendsto (fun d => truncate (dualTerm s r hb hc e a v (σ d)) z) atTop
      (𝓝 (twin (s.axis hb) (r.axis hb) (multiplier D) v z)) := by
  refine (((matrix_limit s r hb v.2.1 v.2.2 z).comp q).mul
    (multiplier_limit h (v.1,v.2.1,z))).congr' ?_
  filter_upwards [q.eventually (rep_agrees z)] with d hz
  rw [truncate,ite_eq_left hz]
  rfl

theorem dual_limit (v : Index) :
    Tendsto (fun d => ∑' z, truncate (dualTerm s r hb hc e a v (σ d)) z) atTop
      (𝓝 (pull (s.axis hb) (r.axis hb) (multiplier D) v)) :=
  tendsto_tsum_of_dominated_convergence
    ((box_sum (joint_positive ((scale_pos hc).trans_le e))).mul_left (jointBound B))
    (dualTerm_limit s r hb hc e a q h v)
    (Eventually.of_forall (fun d => dualTerm_bound s r hb hc e a v (σ d)))

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
