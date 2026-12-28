import KSVacuum.GaugeLiftEnergy

/-!
# The vertex Poincaré inequality

Parseval on each finite polynomial space converts the sum of the scalar
estimates to a bound for the orthogonal projection. Its strong limit
gives the full estimate on the orthogonal complement of all invariants.
-/

noncomputable section
open MeasureTheory Filter Topology Finset Module
open scoped InnerProductSpace
namespace KSVacuum.Physical
open Haar

variable {N n : ℕ} (hn : 0 < N) {ι : Type} [Fintype ι]
namespace Poly
attribute [local instance] complete

theorem project_parseval (b : OrthonormalBasis ι ℂ (space N n)) (w : Hilbert N) :
    ∑ i, ‖⟪(b i).val,w⟫_ℂ‖^2 = ‖proj N n w‖^2 := by
  let y := (space N n).orthogonalProjectionOnto w
  refine Eq.trans ?_ (b.sum_sq_norm_inner_right y)
  apply sum_congr rfl
  intro i _
  have k : w - proj N n w ∈ (space N n)ᗮ :=
    Submodule.sub_starProjection_mem_orthogonal _
  have e := (Submodule.mem_orthogonal _ _).mp k _ (b i).property
  rw [inner_sub_right,sub_eq_zero] at e
  rw [e]
  rfl

theorem coeff_parseval (b : OrthonormalBasis ι ℂ (space N n)) (w : Hilbert N) :
    ∑ i, ‖coeffWave hn (b i).val w‖^2 = ‖proj N n w‖^2 := by
  let v (i : ι) := coeffWave hn (b i).val w
  have k (U : Config N) :
      ∑ i, ‖⟪(b i).val,pull hn (readGauge U) w⟫_ℂ‖^2 = ‖proj N n w‖^2 := by
    rw [project_parseval,proj,gauge_projection,(pull hn _).norm_map]
  have h : ∀ᵐ U ∂law N, ∑ i, ‖v i U‖^2 = ‖proj N n w‖^2 := by
    filter_upwards [ae_all_iff.mpr (fun i => coeff_value hn (b i).val w)] with U e
    simp only [v,e]
    exact k U
  have t := integral_congr_ae h
  rw [integral_finsetSum _ (f := fun i U => ‖v i U‖^2)
    (fun i _ => amplitude_integrable (v i))] at t
  simpa only [amplitude_mass,integral_const,probReal_univ,one_smul] using t

theorem projected_vertex_floor (v : States hn .full) (h : v.val ∈ (invariant hn)ᗮ) (n : ℕ) :
    3/4 * ‖proj N n v.val‖^2 ≤ ∑ i, ‖proj N n (vertexD hn i v)‖^2 := by
  let b := stdOrthonormalBasis ℂ (space N n)
  have h := Finset.sum_le_sum (s := univ) (fun i _ => coeff_floor hn (b i).val v h)
  rw [← mul_sum,coeff_parseval,sum_comm] at h
  simp only [coeff_parseval] at h
  exact h

end Poly

theorem vertex_floor (v : States hn .full) (h : v.val ∈ (invariant hn)ᗮ) :
    3/4 * ‖v‖^2 ≤ vertical v := by
  have a := ((Poly.converges v.val).norm.pow 2).const_mul (3/4:ℝ)
  have d : Tendsto (fun n => ∑ i, ‖Poly.proj N n (vertexD hn i v)‖^2) atTop
      (𝓝 (vertical v)) := tendsto_finsetSum _ fun i _ => (Poly.converges _).norm.pow 2
  exact le_of_tendsto_of_tendsto a d (Eventually.of_forall (Poly.projected_vertex_floor hn v h))

end KSVacuum.Physical
