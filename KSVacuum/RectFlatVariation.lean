import KSVacuum.RectFlatLimit

/-!
# The actual free variation in the reconstructed fiber through the identity
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.Linearized

open Atlas Folding
variable {k n m l r N M T : ℕ}
variable {U : ℝ → Edge N M T → GroupQ} {A : Edge N M T → ℍ}
  (x : Vert N M T) (i j : Fin 3)
variable [NeZero N] [NeZero M] [NeZero T]
open Mesh Atlas.ArrayChart
variable [NeZero n] [NeZero m] [NeZero l]
variable (P : Mesh k N M T n m l) (w : Window k) (Y : P.Residual → Color)

def curve (t : ℝ) := P.fields w 1 (t • Y)

def velocity (e : Edge N M T) := deriv (fun t => reprQ (curve P w Y t e)) 0

theorem curve_family (e : Edge N M T) : FamilyAt 0 (fun t => curve P w Y t e) := by
  apply P.fields_family (B := fun _ : ℝ => 1) (y := fun t => t • Y) _ _ w _ e
  · intro a
    exact .const _
  · intro a
    simp only [Pi.smul_apply]
    fun_prop
  simpa only [zero_smul] using P.trivial_mem w

theorem curve_tangent : Tangent (curve P w Y) (velocity P w Y) := by
  constructor
  · rw [curve,zero_smul,P.fields_one]
  intro e
  have h := curve_family P w Y e
  unfold FamilyAt at h
  exact (h.differentiableAt (by simp)).hasDerivAt

theorem curve_in :
    ∀ᶠ t : ℝ in 𝓝 0, t • Y ∈ coords w.free P.Residual := by
  have h : Continuous (fun t : ℝ => t • Y) := continuous_id.smul continuous_const
  refine (h.tendsto 0) ((coords_open _ _).mem_nhds ?_)
  simpa only [zero_smul] using (P.trivial_mem w).2

theorem curve_block :
    ∀ᶠ t : ℝ in 𝓝 0, P.block (curve P w Y t) = 1 := by
  filter_upwards [curve_in P w Y] with t ht
  exact P.fields_block 1 w (P.trivial_mem w).1 ht

theorem coercivity : ∑ e, ‖Y e‖^2 ≤ curlCost k * energy (velocity P w Y) := by
  apply (curve_tangent P w Y).quadratic
  filter_upwards [curve_in P w Y] with t ht
  have q := P.free_squares w (P.trivial_mem w).1 ht
  simpa only [curve,Pi.smul_apply,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,← Finset.mul_sum]
    using q

end KSVacuum.Haar.Forest.Rect.Linearized
