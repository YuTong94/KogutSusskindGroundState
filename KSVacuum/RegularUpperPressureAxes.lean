import KSVacuum.RegularUpperPressurePositive
import KSVacuum.RegularUpperPressureMonotone
import KSVacuum.RegularUpperPair

/-!
# Comparing arbitrary rectangular counts via unmarked split transfers
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Physical.PW.Micro TreeChart.RegularAction
namespace MicroSlice
variable {a c : ℝ} {N M T N' M' T' : ℕ}
variable [NeZero N] [NeZero M] [NeZero T] [NeZero N'] [NeZero M'] [NeZero T']

/-- The split transfer identities at each finite refinement, and the
independent convergence to the continuous sampled kernel. -/
structure PlaneTransfers (a c : ℝ) : Prop where
  limit : ∀ (N M T : ℕ) [NeZero N] [NeZero M] [NeZero T],
    Tendsto (fun n : ℕ => Z₀ N M (T*2^n) a (c/2^n)) atTop (𝓝 (Z N M T a c))
  east : ∀ (M T : ℕ) [NeZero M] [NeZero T] (n : ℕ),
    ∃ K, Kernel K ∧ ∀ (N : ℕ) [NeZero N],
      Z₀ N M T a (c/2^n) = cycle (planeLaw M T) N (fun _ => K)
  north : ∀ (T N : ℕ) [NeZero T] [NeZero N] (n : ℕ),
    ∃ K, Kernel K ∧ ∀ (M : ℕ) [NeZero M],
      Z₀ N M T a (c/2^n) = cycle (planeLaw T N) M (fun _ => K)
  time : ∀ (N M : ℕ) [NeZero N] [NeZero M] (n : ℕ),
    ∃ K, Kernel K ∧ ∀ (T : ℕ) [NeZero T],
      Z₀ N M T a (c/2^n) = cycle (planeLaw N M) T (fun _ => K)

variable (d : PlaneTransfers a c)
include d

theorem PlaneTransfers.east_anti (M T : ℕ) [NeZero M] [NeZero T] (h : N ≤ N') :
    Z N' M T a c ^ (1/(N':ℝ)) ≤ Z N M T a c ^ (1/(N:ℝ)) := by
  refine split_root_limit (d.limit N M T) (d.limit N' M T) ?_
  intro n
  obtain ⟨K,g,w⟩ := d.east M (T*2^n) n
  rw [w,w]
  exact g.root_anti _ h

theorem PlaneTransfers.north_anti (T N : ℕ) [NeZero T] [NeZero N] (h : M ≤ M') :
    Z N M' T a c ^ (1/(M':ℝ)) ≤ Z N M T a c ^ (1/(M:ℝ)) := by
  refine split_root_limit (d.limit N M T) (d.limit N M' T) ?_
  intro n
  obtain ⟨K,g,w⟩ := d.north (T*2^n) N n
  rw [w,w]
  exact g.root_anti _ h

theorem PlaneTransfers.time_anti (N M : ℕ) [NeZero N] [NeZero M] (h : T ≤ T') :
    Z N M T' a c ^ (1/(T':ℝ)) ≤ Z N M T a c ^ (1/(T:ℝ)) := by
  refine split_root_limit (d.limit N M T) (d.limit N M T') ?_
  intro n
  obtain ⟨K,g,w⟩ := d.time N M n
  rw [w,w]
  exact split_power _ g h (2^n)

end MicroSlice

end KSVacuum.Haar.Forest.Rect.Mesh
