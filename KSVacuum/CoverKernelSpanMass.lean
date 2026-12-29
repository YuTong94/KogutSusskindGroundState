import KSVacuum.CoverKernelSpanFold

/-!
# Column mass is preserved on every multiple of the torus
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Linearized.Span

open Uneven Uneven.Slab Uneven.Slab.Elliptic
open PeriodicGrid PeriodicGrid.Forms
open Mesh
variable {m N a r : ℕ} [NeZero m] [NeZero N] [NeZero a] {g : AxisMap r}

/-- Nodal column mass applied to arbitrary nonnegative data. -/
theorem nodal_sum (h : ColumnMass g m N) (u : ZMod N → ℝ) (hu : ∀ i, 0 ≤ u i) :
    (r:ℝ) * ∑ j : ZMod m, g.M (cycle u) j.val ≤ ∑ i, u i := by
  have expansion : (∑ i, u i • Pi.single i (1:ℝ)) = u := by
    ext j
    simp [Pi.single_apply]
  have v := congrArg (g.read false N m) expansion
  rw [map_sum] at v
  change (r:ℝ) * ∑ j : ZMod m, g.read false N m u j ≤ _
  rw [←v]
  simp only [map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro i _
  rw [←mul_sum,mul_left_comm]
  exact mul_le_of_le_one_right (hu i) (h false i)

/-- Sampling a folded field sums the nodal observations over the copies. -/
theorem fold_nodes (q : g.Repeats m N) (u : ZMod (N*a) → ℝ) :
    ∑ j : ZMod (m*a), g.M (cycle u) j.val =
      ∑ j : ZMod m, g.M (cycle (folded N a u)) j.val := by
  rw [group_copies (g.M (cycle u))]
  apply sum_congr rfl
  intro j _
  have eq (p : ZMod a) (b : Draw r) :
      g.pos (j.val+(m:ℤ)*p.val) b = g.pos j.val b + (N:ℤ)*p.val := by
    simpa only [Nat.cast_mul] using (repeat_period q p.val).sample j.val b
  simp only [AxisMap.M,sum_avg,eq,folded_cycle,sheets]

theorem copied_mass (q : g.Repeats m N) (h : ColumnMass g m N)
    (a : ℕ) [NeZero a] : ColumnMass g (m*a) (N*a) := by
  intro b x
  cases b
  · let u : ZMod (N*a) → ℝ := Pi.single x 1
    have hu : ∀ i, 0 ≤ folded N a u i := by
      intro i
      apply sum_nonneg
      intro j _
      simp only [u,cycle,Pi.single_apply]
      split <;> norm_num
    change (r:ℝ) * ∑ j : ZMod (m*a), g.M (cycle u) j.val ≤ 1
    rw [fold_nodes q]
    have v := nodal_sum h (folded N a u) hu
    rw [folded_sum] at v
    simpa [u,Pi.single_apply] using v
  exact (edge_mass (repeat_period q a) x).le

end KSVacuum.Haar.Forest.Rect.Linearized.Span
