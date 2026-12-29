import KSVacuum.EllipticCoverEnergyUnit

/-!
# Common source estimates for unit pitch and for arbitrary independent words
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open MeasureTheory Filter LinearMap
open scoped InnerProductSpace ComplexConjugate Topology
variable {n b d k N m L : ℕ} {i j : ℤ}
namespace Exhaustion

open scoped ENNReal
namespace Energy

variable {T M l : ℕ} {c B : ℝ} {g f : AxisMap k}
variable {α : ℝ} {a : Fin 3} {U : Coeff}

def globalCost (B : ℝ) := 1 + totalBound B

theorem total_nonneg (B : ℝ) : 0 ≤ totalBound B :=
  tsum_nonneg fun _ => mul_nonneg (sq_nonneg _) (exp_pos _).le

/-- Conditions used when taking periodic images, including auxiliary square grids. -/
structure Source (k : ℕ) (c B α : ℝ) (U : Coeff) : Prop where
  abs : Summable U
  integrable : Summable (density k α U)
  value : (∑' z, density k α U z) ≤ globalCost B
  force : ∀ z, (k:ℝ) * ‖elastic k c U z‖ ≤ boundaryCost B * exp (-α * length k z)

theorem single_source (hc : 0 < c) (e : scale c ≤ B) (u : Rate B α)
    (l : α ≤ jointExponent B) (a : Fin 3) :
    Source 1 c B α (unitAt a) := by
  refine ⟨unit_sum a,(unit_density a α).summable,(unit_density a α).tsum_eq.trans_le
    (le_add_of_nonneg_right (total_nonneg _)),fun z => ?_⟩
  rw [Nat.cast_one,one_mul]
  exact single_bound hc e a u l z

theorem unit_equation (hc : 0 < c) (e : scale c ≤ B) (u : Rate B α)
    (l : α ≤ jointExponent B) (a : Fin 3) :
    ∃ V : Coeff, Summable V ∧ elastic 1 c (unitAt a) = -pull identityAxis identityAxis V := by
  refine ⟨-elastic 1 c (unitAt a),?_,by rw [pull_id,neg_neg]⟩
  apply Summable.neg
  apply Summable.of_norm_bounded ((space_time_sum u.pos u.pos).mul_left (boundaryCost B))
  intro z
  simpa only [length,Nat.cast_one,div_one,neg_mul,mul_add,neg_add] using single_bound hc e a u l z

variable {s r : Pattern n} [NeZero b] {hb : 0 < b} {hc : 0 < c} {e : scale c ≤ B} {D : Pair}

theorem from_limit (w : Limit s r hb hc e a D) (s₀ : s.p 0 = 0) (r₀ : r.p 0 = 0)
    (u : Rate B α) (l : 2*α ≤ jointExponent B) :
    Source (b*n) c B α (potential D) := by
  have t := density_le l u.pos (potential D) (b*n)
  have d := Summable.of_nonneg_of_le (fun v => by unfold density; positivity) t w.fieldBound.summable
  exact ⟨w.fieldSum,d,((d.tsum_le_tsum t w.fieldBound.summable).trans
    w.fieldBound.bound).trans (le_add_of_nonneg_left zero_le_one),
    w.force s₀ r₀ u (by linarith [u.pos])⟩

theorem Source.images (w : Source k c B α U) (u : 0 < α) (hk : 0 < k) (hc : 0 < c)
    [NeZero T] [NeZero N] [NeZero M] (h : k ≤ N) (q : k ≤ M) :
    let X := periodicField T N M w.abs
    fieldMass k α X ≤ 3 * (budget α * globalCost B) ∧
    ForceEstimate k c (α/2) (boundaryCost B * budget α) X :=
  ⟨(rectangle_bound u hk h q w.abs w.integrable).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left w.value (budget_nonneg α)) (by norm_num)),
    force_estimate u hk h q hc w.abs w.force⟩

theorem single_rectangular [NeZero T] [NeZero N] [NeZero M]
    (hc : 0 < c) (e : scale c ≤ B) (u : Rate B α)
    (l : α ≤ jointExponent B) (a : Fin 3) :
    Minimizes identityAxis identityAxis N M c a (periodicField T N M (unit_sum a)) := by
  obtain ⟨V,v,h⟩ := unit_equation hc e u l a
  exact rectangular_minimum (identity_regular N).toRepeats (identity_regular M).toRepeats
    hc (unit_sum a) v (read_id _) h

end Energy

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
