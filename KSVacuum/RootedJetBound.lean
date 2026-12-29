import KSVacuum.RootedJetSlotRows
import KSVacuum.CoverKernelBlocks

/-!
# Bounded action on absolutely summable cover tensors
-/

noncomputable section
open Filter Topology Finset Real
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.TreeChart.Series

open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow
variable {j r : ℕ} {α C B p : ℝ} {x v : Energy.Lattice}
  {L : Slot → Slot → ℝ} {f : Slots r → ℝ}
variable (a : 0 < α) (h : 0 ≤ C) (hp : 2 ≤ p) (hr : 0 < r)
open Hessian.Cover
variable {K : Slots r → Slots r → ℝ} {D : ℝ}

theorem WithinBudget.mass (b : WithinBudget α x f B) :
    Mass (fun q => weight α x q * |f q|) B :=
  ⟨weighted_nonneg _ _ _,b.1,b.2⟩

theorem unit_weight (a : 0 < α) (x : Energy.Lattice) (q : Slots r) : 1 ≤ weight α x q :=
  Real.one_le_exp_iff.mpr (by positivity)

include a in
theorem WithinBudget.plain (b : WithinBudget α x f B) : Mass (fun q => |f q|) B :=
  b.mass.mono (fun _ => abs_nonneg _) (fun q =>
    le_mul_of_one_le_left (abs_nonneg _) (unit_weight a x q))

def WeightedMatrix (α : ℝ) (x v : Energy.Lattice) (K : Slots r → Slots r → ℝ) (C : ℝ) :=
  ∀ I, WithinBudget α v (K I) (C * weight α x I)

include a h hp hr in
theorem SlotRows.matrix (b : SlotRows C α p x v L) :
    WeightedMatrix (r := r) α x v (Local.kernel L) (Local.rowCost α r * (Local.amplitude C p)^r) :=
  b.tensor a h hp hr

namespace WeightedMatrix
variable (m : WeightedMatrix α x v K D) (b : WithinBudget α x f B) (d : 0 ≤ D)

include m in
theorem terms (f : Slots r → ℝ) (i : Slots r) :
    Mass (fun q => weight α v q * |f i * K i q|) (D * (weight α x i * |f i|)) := by
  have t := (m i).mass.scale (abs_nonneg (f i))
  rw [mul_comm |f i| (D*weight α x i),mul_assoc D] at t
  refine t.mono (fun _ => mul_nonneg (exp_pos _).le (abs_nonneg _)) (fun q => ?_)
  rw [abs_mul,mul_left_comm]

include m b d

theorem action : WithinBudget α v (fun q => ∑' i, f i * K i q) (D * B) := by
  have t := (b.mass.scale d).weighted (u := fun i q => f i * K i q)
    (m.terms f) (fun _ => (exp_pos _).le)
  exact ⟨t.summable,t.bound⟩

include a in
theorem joint : Summable (Function.uncurry (fun i q => f i * K i q)) := by
  apply (b.mass.scale d).absolute_blocks
  intro i
  have s := (m i).plain a
  have t := s.scale (abs_nonneg (f i))
  rw [mul_comm |f i| (D*weight α x i),mul_assoc D] at t
  simpa only [abs_mul] using t

include a in
theorem converges (q : Slots r) : Summable (fun i => f i * K i q) :=
  (m.joint a b d).prod_symm.prod_factor q

end WeightedMatrix

include a h hp hr in
theorem SlotRows.action (b : SlotRows C α p x v L) (u : WithinBudget (r := r) α x f B) :
    WithinBudget α v (slotAction L f)
      (Local.rowCost α r * (Local.amplitude C p)^r * B) :=
  (b.matrix a h hp hr).action u
    (mul_nonneg (Local.rowCost_nonneg a r) (pow_nonneg (Local.amp_nonneg h hp) _))

end KSVacuum.Haar.Forest.Rect.TreeChart.Series
