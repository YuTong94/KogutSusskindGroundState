import KSVacuum.CoverKernelSpanMass

/-!
# Replicating regular axes and the common elliptic response families
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Linearized.Span

open Uneven Uneven.Slab Uneven.Slab.Elliptic
open PeriodicGrid PeriodicGrid.Forms
open Mesh
variable {m N a r : ℕ} [NeZero m] [NeZero N] [NeZero a] {g : AxisMap r}

/-- Jensen's inequality recovers the nodal operator bound on any finite copy. -/
theorem regular_of_mass (q : g.Repeats m N) (h : ColumnMass g m N)
    (pitch : ∀ j, 100 * (g.t (j+1) - g.t j) ≤ 101 * (r:ℤ))
    (straight : ∀ j b, g.pos (j+1) b - g.pos j b ≥ (r:ℤ) ∧
      100 * (g.pos (j+1) b - g.pos j b) ≤ 101 * (r:ℤ)) :
    g.Regular m N := by
  refine ⟨q,pitch,straight,?_⟩
  intro e u
  cases e
  · have hr := g.large
    let : NeZero r := ⟨by omega⟩
    have t := nodal_sum h (fun i => u i ^ 2) (fun i => sq_nonneg _)
    refine le_trans ?_ (t.trans (le_mul_of_one_le_left (by positivity) (by norm_num)))
    exact mul_le_mul_of_nonneg_left
      (sum_le_sum fun _ _ => square_avg _) (Nat.cast_nonneg _)
  exact q.edge_upper u

theorem copied_regular (q : g.Regular m N) (h : ColumnMass g m N) (a : ℕ) [NeZero a] :
    g.Regular (m*a) (N*a) :=
  regular_of_mass (repeat_period q.toRepeats a) (copied_mass q.toRepeats h a)
    q.pitch q.straight

variable {l M : ℕ} [NeZero l] [NeZero M] {f : AxisMap r} {c B β : ℝ}

/-- Independent east and north repetition preserves every translated pulse
family and keeps the exponent and cost unchanged. -/
theorem copied_family (q : PeriodicGrid.Family g f m l N M c B β)
    (a b : ℕ) [NeZero a] [NeZero b] :
    PeriodicGrid.Family g f (m*a) (l*b) (N*a) (M*b) c B β := by
  refine ⟨copied_regular q.east q.massX a,copied_regular q.north q.massY b,
    copied_mass q.east.toRepeats q.massX a,copied_mass q.north.toRepeats q.massY b,?_⟩
  intro i x y
  obtain ⟨u,v,e,d,k,h,w⟩ := q.sources i x y
  exact ⟨u,v,e,d,repeat_period k a,repeat_period h b,w⟩

/-- Enlarge a common square by a multiple of the copied axis factor. -/
def copied_tiling {L o : ℕ} [NeZero L] (q : Tiling g m L o)
    (a b : ℕ) [NeZero b] (h : a ∣ b) :
    Tiling g (m*a) (L*b) (o*b) :=
  ⟨q.count*b,inferInstance,repeat_period q.repeats b,copied_mass q.repeats q.mass b,
    mul_dvd_mul q.divides (dvd_refl b),Nat.mul_le_mul q.room (Nat.le_of_dvd (NeZero.pos b) h)⟩

end KSVacuum.Haar.Forest.Rect.Linearized.Span
