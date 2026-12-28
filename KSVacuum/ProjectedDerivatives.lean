import KSVacuum.ClosedGenerators

/-!
# Nested approximations of the infinitesimal generators

Each derivative after polynomial projection is a bounded operator on
the entire Hilbert space. These operators describe the form domain via
a family of continuous tests.
-/

noncomputable section
open Filter Topology Finset
open scoped InnerProductSpace
namespace KSVacuum.Physical.Poly
open Haar
attribute [local instance] complete

variable {N n m : ℕ} {hn : 0 < N} {i : Generator N} {v w : Hilbert N} {j : Sector}

def proj (N n : ℕ) := (space N n).starProjection

theorem proj_member (n : ℕ) (v : Hilbert N) : proj N n v ∈ space N n :=
  ((space N n).orthogonalProjectionOnto v).property

theorem nested (h : m ≤ n) (v : Hilbert N) :
    proj N m (proj N n v) = proj N m v := by
  apply Submodule.eq_starProjection_of_mem_orthogonal (proj_member _ _)
  have e : v - proj N m v ∈ (space N m)ᗮ := Submodule.sub_starProjection_mem_orthogonal _
  have f : v - proj N n v ∈ (space N m)ᗮ :=
    Submodule.orthogonal_le (mono h) (Submodule.sub_starProjection_mem_orthogonal _)
  rw [show proj N n v - proj N m v = (v - proj N m v) - (v - proj N n v) by abel]
  exact Submodule.sub_mem _ e f

def projectedD (hn : 0 < N) (i : Generator N) (n : ℕ) :=
  (fieldDerivative (encode hn n) i).comp (space N n).orthogonalProjectionOnto

theorem deriv_projected (hn : 0 < N) (i : Generator N) (n : ℕ) (v : Hilbert N) :
    HasDerivAt (orbit hn i (proj N n v)) (projectedD hn i n v) 0 :=
  (smooth (encode hn n ((space N n).orthogonalProjectionOnto v)) i).hasDerivAt

theorem project_derivative (n : ℕ) (h : HasDerivAt (orbit hn i v) w 0) :
    projectedD hn i n v = proj N n w := by
  let A := (proj N n).restrictScalars ℝ
  have k : HasDerivAt (A ∘ orbit hn i v) (proj N n w) 0 :=
    A.hasFDerivAt.comp_hasDerivAt _ h
  have e : A ∘ orbit hn i v = orbit hn i (proj N n v) := funext fun t =>
    flow_projection hn n i t v
  rw [e] at k
  exact (deriv_projected hn i n v).unique k

theorem project_partialD (n : ℕ) (v : States hn j) (i : Generator N) :
    projectedD hn i n v.val = proj N n (partialD hn j i v) :=
  project_derivative n (smooth v i).hasDerivAt

theorem derivative_nested (hn : 0 < N) (i : Generator N) (h : m ≤ n) (v : Hilbert N) :
    proj N m (projectedD hn i n v) = projectedD hn i m v := by
  rw [← project_derivative m (deriv_projected hn i n v)]
  exact (deriv_projected hn i m (proj N n v)).unique (by
    rw [nested h]; exact deriv_projected hn i m v)

theorem derivative_diff (hn : 0 < N) (i : Generator N) (h : m ≤ n) (v : Hilbert N) :
    ‖projectedD hn i n v - projectedD hn i m v‖^2 =
      ‖projectedD hn i n v‖^2 - ‖projectedD hn i m v‖^2 := by
  let u := projectedD hn i n v
  let w := projectedD hn i m v
  have f : w ∈ space N m := by unfold w; rw [← derivative_nested hn i h]; exact proj_member m u
  have e : u - w ∈ (space N m)ᗮ := by
    unfold w
    rw [← derivative_nested hn i h]
    exact Submodule.sub_starProjection_mem_orthogonal _
  have k := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _
    ((Submodule.mem_orthogonal _ _).mp e w f)
  rw [add_sub_cancel] at k
  change ‖u-w‖^2 = ‖u‖^2 - ‖w‖^2
  linarith only [k]

def probe (hn : 0 < N) (n : ℕ) (v : Hilbert N) :=
  ∑ i, ‖projectedD hn i n v‖^2

theorem probe_continuous (hn : 0 < N) (n : ℕ) : Continuous (probe hn n) :=
  continuous_finsetSum _ fun i _ => (projectedD hn i n).continuous.norm.pow _

theorem probe_le (n : ℕ) (v : States hn j) : probe hn n v.val ≤ casimir v := by
  apply sum_le_sum
  intro i _
  rw [project_partialD]
  exact pow_le_pow_left₀ (norm_nonneg _) (Submodule.norm_starProjection_apply_le (space N n) _) _

theorem probe_limit (v : States hn j) :
    Tendsto (fun n => probe hn n v.val) atTop (𝓝 (casimir v)) := by
  unfold probe casimir
  simp_rw [project_partialD]
  exact tendsto_finsetSum _ (fun i _ => (converges _).norm.pow 2)

end KSVacuum.Physical.Poly
