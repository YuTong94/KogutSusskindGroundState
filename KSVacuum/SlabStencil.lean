import KSVacuum.SlabMetric

/-!
# Positivity and support in four output spacings of each one-dimensional kernel
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab

variable {k m N : ℕ} [NeZero N] {g f : AxisMap k}
open Hessian

def kernel1 (g : AxisMap k) (e : Bool) (j : ZMod m) (x : ZMod N) :=
  g.read e N m (Pi.single x 1) j

omit [NeZero N] in
theorem kernel1_nonneg (g : AxisMap k) (e : Bool) (j : ZMod m) (x : ZMod N) :
    0 ≤ kernel1 g e j x := by
  let u := cycle (Pi.single x (1:ℝ))
  have a (z : ℤ) : 0 ≤ u z := by simp [u,cycle,Pi.single_apply]; split <;> norm_num
  change 0 ≤ g.sample e u j.val
  cases e
  · change 0 ≤ (Fintype.card (Draw k) : ℝ)⁻¹ * ∑ b, u (g.pos j.val b)
    exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => a _)
  change 0 ≤ (Fintype.card (Draw k) : ℝ)⁻¹ *
    ∑ b, (k:ℝ)⁻¹ * segment u (g.pos j.val b) (g.pos (j.val+1) b)
  exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => mul_nonneg (by positivity)
    (sum_nonneg fun _ _ => a _))

theorem knot_support (g : AxisMap k) (j : ZMod m) (b : Draw k)
    {z : ℤ} (hl : g.pos j.val b ≤ z) (hr : z ≤ g.pos (j.val+1) b) :
    (Hessian.Grid.cycle N).dist (z:ZMod N) (knot g N j) ≤ 4*k := by
  have x := (g.inside j.val b).1
  have y := (g.inside (j.val+1) b).2
  have l := (g.span (j.val-1)).2
  rw [sub_add_cancel] at l
  have r := (g.span j.val).2
  have s := (g.span (j.val+1)).2
  apply (cycle_dist _ _).trans
  omega

theorem kernel1_support {e : Bool} {j : ZMod m} {x : ZMod N}
    (h : kernel1 g e j x ≠ 0) :
    (Hessian.Grid.cycle N).dist x (knot g N j) ≤ 4*k := by
  by_contra! d
  let u := cycle (Pi.single x (1:ℝ))
  have a (b : Draw k) (z : ℤ) (hl : g.pos j.val b ≤ z) (hr : z ≤ g.pos (j.val+1) b) : u z = 0 := by
    have e : (z:ZMod N) ≠ x := by
      intro e
      exact d.not_ge (e ▸ knot_support g j b hl hr)
    exact Pi.single_eq_of_ne e _
  apply h
  change g.sample e u j.val = 0
  cases e
  · change (Fintype.card (Draw k) : ℝ)⁻¹ * ∑ b, u (g.pos j.val b) = 0
    rw [sum_eq_zero (fun b _ => a b _ le_rfl (g.ordered j.val b).le),mul_zero]
  change (Fintype.card (Draw k) : ℝ)⁻¹ *
    ∑ b, (k:ℝ)⁻¹ * segment u (g.pos j.val b) (g.pos (j.val+1) b) = 0
  refine mul_eq_zero_of_right _ (sum_eq_zero fun b _ => mul_eq_zero_of_right _ ?_)
  apply sum_eq_zero
  intro i hi
  have z := mem_range.mp hi
  exact a b _ (by omega) (by omega)

end KSVacuum.Uneven.Slab
