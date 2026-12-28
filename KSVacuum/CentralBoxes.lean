import KSVacuum.ResidualCells

/-!
# Small residual boxes covering the high-probability ball
-/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal KSVacuum.Haar InnerProductSpace
namespace KSVacuum.Atlas
open Initialization Initialization.Cells Haar
set_option maxRecDepth 6000

variable {S N : ℕ} (hn : 0 < N) (hS : 2 ≤ S) (hN : N ≤ S)

open scoped Classical
variable {p : Clean N S} {x y : Residual N} {R : ℝ}

def central (R : ℝ) : Finset (Clean N S) :=
  Finset.univ.filter (fun p => ∃ z ∈ region p, ‖z‖ < R)

include hn hS hN in
theorem diameter (hx : x ∈ region p) (hy : y ∈ region p) :
    ‖x-y‖ ≤ 1/(S:ℝ)^99 := by
  have hs : 0 < S := by omega
  apply le_of_sq_le_sq _ (by positivity)
  rw [EuclideanSpace.norm_sq_eq]
  calc
    _ ≤ ∑ _i : Label N, mesh S ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      apply pow_le_pow_left₀ (norm_nonneg _)
      change ‖x i - y i‖ ≤ _
      have t := hx i.1 i.2 (mem_univ _)
      have k := hy i.1 i.2 (mem_univ _)
      rw [Real.norm_eq_abs,abs_le]
      constructor <;> linarith [t.1,t.2,k.1,k.2]
    _ = ↑(Fintype.card (Label N)) * mesh S ^ 2 := by simp
    _ ≤ 6*S^2 * mesh S ^ 2 := mul_le_mul_of_nonneg_right (label_count hn hS hN) (sq_nonneg _)
    _ ≤ _ := by unfold mesh; field_simp; norm_num

include hn hS hN in
theorem central_small (hp : p ∈ central R) (hr : 1/(S:ℝ)^99 ≤ R) (hx : x ∈ region p) :
    ‖x‖ ≤ 2*R := by
  obtain ⟨z,hz,k⟩ := (Finset.mem_filter.mp hp).2
  linarith [norm_sub_norm_le x z,diameter hn hS hN hx hz]

include hS in
theorem region_disjoint (a : Finset (Clean N S)) : (a : Set (Clean N S)).PairwiseDisjoint region := by
  intro p _ q _ h
  exact Set.disjoint_left.mpr fun x hx hy => h (store_injective
    (((region_iff hS p x).mp hx).symm.trans ((region_iff hS q x).mp hy)))

include hS in
theorem central_cover (hr : R ≤ reach S) :
    ball (0 : Residual N) R ⊆ ⋃ p ∈ central (N := N) (S := S) R, region p := by
  intro x hx
  have t : (chartGrid hS).good (encode hS x) := by
    intro i
    apply chart_radius
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le x i).trans_lt ((mem_ball_zero_iff.mp hx).trans_le hr)
  obtain ⟨p,hp⟩ := (stored_good hS).mp t
  have h := (region_iff hS p x).mpr hp.symm
  exact Set.mem_iUnion₂.mpr ⟨p,Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,x,h,mem_ball_zero_iff.mp hx⟩,h⟩

variable {T : Residual N →ₗ[ℝ] Residual N} {l u : ℝ}

include hS in
theorem central_mass (h : Range T l u) (hp : 0 < R) (hr : R ≤ reach S) :
    1 - Fintype.card (Label N)*u / R^2 ≤
      ∑ p ∈ central (S := S) R, (normal T).real (region p) := by
  rw [← measureReal_biUnion_finset (region_disjoint hS (central (N := N) R)) (fun p _ => region_meas hS p)]
  apply le_trans _ (measureReal_mono (central_cover hS hr) (measure_ne_top _ _))
  have t := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) h.energy.1 (R^2)
  have g : (normal T).real (ball 0 R)ᶜ ≤ Fintype.card (Label N)*u/R^2 := by
    apply le_trans _ ((le_div_iff₀' (by positivity)).mpr (t.trans h.energy.2))
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro x hx
    exact pow_le_pow_left₀ hp.le (le_of_not_gt fun k => hx (mem_ball_zero_iff.mpr k)) 2
  rw [measureReal_compl measurableSet_ball,probReal_univ] at g
  linarith

end KSVacuum.Atlas
