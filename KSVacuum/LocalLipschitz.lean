import KSVacuum.HaarWave

/-!
# Local Lipschitz bounds for logarithms and the reciprocal square root

The constants are fixed before any mesh is chosen.
-/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal KSVacuum.Haar InnerProductSpace
namespace KSVacuum.Atlas

variable {d : ℝ} {f g : Color → ℂ}

open Filter Topology

def ambientAngle (q : Q) : Color := fun i => component i q

def correction (d : ℝ) (q : Q) := (Real.sqrt (haarJac d (ambientAngle q)))⁻¹

theorem angle_smooth (n : ℕ) : ContDiff ℝ n ambientAngle :=
  contDiff_pi.mpr fun i => component_smooth i n

theorem correction_pos (h : LinkBox d) {p : SU2} (hp : p ∈ patch d) :
    0 < correction d p := inv_pos.mpr (Real.sqrt_pos.mpr (h.jac_pos hp.2))

theorem correction_smooth (h : LinkBox d) :
    ContDiffAt ℝ 1 (correction d) 1 := by
  have e : 0 < haarJac d (ambientAngle 1) := h.jac_pos h.one_mem.2
  have a := ((haarJac_smooth d 1).comp (angle_smooth 1)).contDiffAt (x := 1)
  exact (a.sqrt e.ne').inv (Real.sqrt_pos.mpr e).ne'

structure Estimates (d r C : ℝ) : Prop where
  pos : 0 < r
  nonneg : 0 ≤ C
  contains : ∀ p : SU2, gap p < r → p ∈ patch d
  angle_bound : ∀ p q : SU2, gap p < r → gap q < r →
    ‖angle p - angle q‖ ≤ C*‖(p:Q)-q‖
  relative : ∀ p q : SU2, gap p < r → gap q < r →
    |correction d p - correction d q| ≤ C*‖(p:Q)-q‖ * correction d p

theorem LinkBox.estimates (h : LinkBox d) : ∃ r C, Estimates d r C := by
  have a := (angle_smooth 1).contDiffAt (x := 1)
  have b := correction_smooth h
  obtain ⟨K,A,ha,hA⟩ := a.exists_lipschitzOnWith
  obtain ⟨L,B,hb,hB⟩ := b.exists_lipschitzOnWith
  have p : 0 < correction d 1 := by
    simpa only [Submonoid.coe_one] using correction_pos h (p := 1) h.one_mem
  let c := correction d 1/2
  have pc : 0 < c := half_pos p
  have e : ‖ambientAngle 1‖ < d := by
    have a0 : ambientAngle 1 = 0 := by ext i; exact component_one i
    rw [a0,norm_zero]; exact h.pos
  have z : ∀ᶠ q in 𝓝 (1:Q), q ∈ A ∧ q ∈ B ∧ ‖ambientAngle q‖ < d ∧ c < correction d q := by
    filter_upwards [ha,hb,a.continuousAt.norm.eventually (gt_mem_nhds e),
      b.continuousAt.eventually (lt_mem_nhds (half_lt_self p))] with q hq hq' h1 h2
    exact ⟨hq,hq',h1,h2⟩
  obtain ⟨r,hr,ht⟩ := Metric.eventually_nhds_iff.mp z
  have t (q : SU2) (hq : gap q < min r (Chart.width/4)) :
      (q:Q) ∈ A ∧ (q:Q) ∈ B ∧ ‖angle q‖ < d ∧ c < correction d q :=
    ht (y := (q:Q)) (by rw [dist_eq_norm]; exact (lt_min_iff.mp hq).1)
  refine ⟨min r (Chart.width/4), max (K:ℝ) (L/c),lt_min hr
    (div_pos Chart.width_pos (by norm_num)),by positivity,fun q hq =>
    ⟨(lt_min_iff.mp hq).2,(t q hq).2.2.1⟩,?_,?_⟩
  · intro u v hu hv
    have f := hA.dist_le_mul _ (t u hu).1 _ (t v hv).1
    rw [dist_eq_norm,dist_eq_norm] at f
    exact f.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  intro u v hu hv
  have f := hB.dist_le_mul _ (t u hu).2.1 _ (t v hv).2.1
  rw [dist_eq_norm,dist_eq_norm,Real.norm_eq_abs] at f
  apply f.trans
  calc
    _ = L/c * ‖(u:Q)-v‖ * c := by field_simp
    _ ≤ _ := by gcongr; exact le_max_right _ _; exact (t u hu).2.2.2.le

end KSVacuum.Atlas
