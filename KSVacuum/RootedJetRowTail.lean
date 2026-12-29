import KSVacuum.RootedJetReconstruction
import KSVacuum.CoverKernelLimit

/-!
# Uniform exponential tails of the intermediate slot product
-/

noncomputable section
open Filter Topology MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace ENNReal
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas TreeChart TreeChart.Series Linearized Real Finset
open Uneven.Slab.Elliptic.Exhaustion hiding origin project
open Energy.Flow Hessian.Cover
variable {α C p q : ℝ} {x y v : Energy.Lattice}
  {L Z : Series.Slot → Series.Slot → ℝ}
  (h : 0 < α) (u : 0 ≤ C) (b : 2 ≤ p) (c : 2 ≤ q)
  (a : SlotRows C α p x y L) (d : SlotRows C α q y v Z)
  (i j : Series.Slot) (R : ℕ)

def productMass (p q α C : ℝ) (x : Energy.Lattice) (i : Series.Slot) :=
  (Local.amplitude C q * Jets.moment 2 (α/2)) *
    (exp (α*slotDistance x i/p) * (Local.amplitude C p * (1+(slotDistance x i:ℝ))^2))

include h u c d in
theorem second_entry (z : Series.Slot) (t : R ≤ slotDistance y z) :
    |Z z j| ≤ Local.amplitude C q * Jets.moment 2 (α/2) * exp (-(α/2)*R) *
      exp (α*slotDistance y z) := by
  have e := d.plain z {j}
  rw [sum_singleton,add_comm] at e
  apply e.trans
  have f := Local.amp_nonneg u c
  apply (mul_le_mul_of_nonneg_left (Jets.power_bound (half_pos h) 2 _ (Nat.cast_nonneg _)) f).trans
  rw [← mul_assoc,mul_assoc _ (exp (-(α/2)*R)),← exp_add]
  apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (mul_nonneg f (by
    unfold Jets.moment; positivity))
  linarith only [mul_le_mul_of_nonneg_left (Nat.cast_le.mpr t :
    (R:ℝ) ≤ slotDistance y z) h.le]

include h u c a d

theorem product_tail :
    |rowCompose L Z i j - ∑ z ∈ markedBox y R, L i z * Z z j| ≤
      productMass p q α C x i * exp (-(α/2)*R) := by
  let f (z : Series.Slot) := L i z * Z z j
  let small (z : Series.Slot) := if z ∈ markedBox y R then f z else 0
  let rest (z : Series.Slot) := if z ∈ markedBox y R then 0 else f z
  have cut (z : Series.Slot) (e : z ∉ markedBox y R) : small z = 0 := ite_eq_right e
  have m := Mass.of_partials (f := fun z => exp (α*slotDistance y z) * |L i z|)
    (fun _ => mul_nonneg (exp_pos _).le (abs_nonneg _)) (a.rich i)
  have n : 0 ≤ Local.amplitude C q * Jets.moment 2 (α/2) * exp (-(α/2)*R) := by
    have := Local.amp_nonneg u c
    unfold Jets.moment
    positivity
  have r := (m.scale n).dominates (g := rest) (by
    intro z
    by_cases w : z ∈ markedBox y R
    · rw [show rest z = 0 from ite_eq_left w,abs_zero]
      exact mul_nonneg n (m.nonneg z)
    have l : R ≤ slotDistance y z := le_of_not_gt fun e =>
      w (mem_product.mpr ⟨slot_of_distance y R z.1 e.le,mem_univ _⟩)
    rw [show rest z = L i z * Z z j from ite_eq_right w,abs_mul,mul_comm]
    exact (mul_le_mul_of_nonneg_right (second_entry h u c d j R z l) (abs_nonneg _)).trans_eq
      (mul_assoc ..))
  have t := (summable_of_ne_finset_zero (s := markedBox y R) cut).tsum_add r.1
  have e : (fun z => small z + rest z) = f := by
    funext z
    unfold small rest
    split <;> simp
  rw [e,tsum_eq_sum cut,sum_congr (s₁ := markedBox y R) (s₂ := markedBox y R)
    (f := small) (g := f) rfl (fun z h => ite_eq_left h)] at t
  change |(∑' z, f z) - _| ≤ _
  rw [t]
  change |(∑ z ∈ markedBox y R, f z) + _ - ∑ z ∈ markedBox y R, f z| ≤ _
  rw [add_sub_cancel_left]
  exact r.2.trans_eq (by unfold productMass; ring)

end KSVacuum.Haar.Forest.Rect.Mesh
