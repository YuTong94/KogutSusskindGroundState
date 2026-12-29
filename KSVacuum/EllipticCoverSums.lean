import KSVacuum.EllipticCoverDecay

/-!
# Absolute summability of the lifted fields on the infinite space-time lattice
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

def ray (α : ℝ) (i : ℤ) := exp (-α*i.natAbs)

theorem ray_sum (h : 0 < α) : Summable (ray α) := by
  have a : Summable (fun i : ℕ => exp (-α*i)) := by
    have g := summable_geometric_of_lt_one (exp_pos (-α)).le (exp_lt_one_iff.mpr (neg_neg_of_pos h))
    simpa only [mul_comm (-α),exp_natCast_mul] using g
  rw [summable_int_iff_summable_nat_and_neg]
  constructor <;> simpa only [ray,Int.natAbs_neg,Int.natAbs_natCast] using a

def boxWeight (α : ℝ) (z : ℤ × ℤ) := exp (-(α * radius z.1 z.2))

theorem box_sum (h : 0 < α) : Summable (boxWeight α) := by
  have a := ray_sum (half_pos h)
  have d : 0 ≤ ray (α/2) := fun _ => (exp_pos _).le
  refine Summable.of_nonneg_of_le (fun _ => (exp_pos _).le) ?_ (a.mul_of_nonneg a d d)
  rintro ⟨x,y⟩
  simp only [ray,boxWeight,← exp_add,exp_le_exp]
  have u : (x.natAbs:ℝ) ≤ radius x y := by unfold radius; exact_mod_cast le_max_left _ _
  have v : (y.natAbs:ℝ) ≤ radius x y := by unfold radius; exact_mod_cast le_max_right _ _
  nlinarith

theorem space_time_sum {β : ℝ} (h : 0 < α) (p : 0 < β) :
    Summable (fun z : Index => exp (-(α * radius z.2.2.1 z.2.2.2 + β * z.1.natAbs))) := by
  have a : Summable (fun _ : Fin 3 => (1:ℝ)) := (hasSum_fintype _).summable
  have u := a.mul_of_nonneg (box_sum h) (fun _ => zero_le_one) (fun _ => (exp_pos _).le)
  have b := (ray_sum p).mul_of_nonneg u (fun _ => (exp_pos _).le)
    (fun _ => mul_nonneg zero_le_one (exp_pos _).le)
  refine b.congr fun z => ?_
  simp only [ray,boxWeight,one_mul,← exp_add,exp_eq_exp]
  ring

variable [NeZero b] (s r : Pattern n) (hb : 0 < b) (hc : 0 < c) (e : scale c ≤ B) (a : Fin 3)
variable {D : Pair} (q : Tendsto σ atTop atTop)
  (h : Tendsto (sequence s r hb hc e a ∘ σ) atTop (𝓝 D))

include q h in
theorem multiplier_sum : Summable (multiplier D) := by
  have u := joint_positive ((scale_pos hc).trans_le e)
  apply Summable.of_norm_bounded ((space_time_sum u u).mul_left (jointBound B))
  intro z
  simpa only [coarseDecay,mul_add] using coarse_bound_limit s r hb hc e a q h z

include q h in
theorem potential_sum (s₀ : s.p 0 = 0) (r₀ : r.p 0 = 0) : Summable (potential D) := by
  have u : 0 < spatialExponent B := half_pos (spatialRate_pos ((scale_pos hc).trans_le e))
  have y : 0 < (↑(b*n):ℝ) := by have := s.large; positivity
  exact Summable.of_norm_bounded
    ((space_time_sum (div_pos u y) (timeRate_pos B)).mul_left (jointBound B))
    (fine_bound_limit s r hb hc e a q h s₀ r₀)

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
