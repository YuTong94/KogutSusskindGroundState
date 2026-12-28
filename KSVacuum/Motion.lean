import KSVacuum.GaugeHamiltonian

/-!
# Composing isometric motions of the link variables

Strong continuity suffices to differentiate the product of two
motions at the identity, with derivatives added in the ambient L².
-/

noncomputable section
open Filter Topology
namespace KSVacuum.Physical
open Haar

variable {N : ℕ} {hn : 0 < N}

theorem flow_continuous (hn : 0 < N) (i : Generator N) (v : Hilbert N) :
    Tendsto (fun t => flow hn i t v) (𝓝 0) (𝓝 v) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h := (Poly.converges v).eventually (Metric.ball_mem_nhds _ (show 0 < ε/3 by positivity))
  obtain ⟨n,hn'⟩ := h.exists
  let z := Poly.approx hn n v
  have a : dist z.val v < ε/3 := hn'
  have t := (smooth z i).continuousAt
  rw [ContinuousAt,orbit_zero] at t
  filter_upwards [Metric.tendsto_nhds.mp t (ε/3) (by positivity)] with s hs
  have e : dist (flow hn i s v) (flow hn i s z.val) < ε/3 := by
    rw [(flow hn i s).isometry.dist_eq,dist_comm]
    exact a
  change dist (flow hn i s z.val) z.val < ε/3 at hs
  exact (dist_triangle _ (flow hn i s z.val) _).trans_lt (by
    linarith only [e,hs,a,dist_triangle (flow hn i s z.val) z.val v])

structure Motion (hn : 0 < N) where
  op : ℝ → Hilbert N →ₗᵢ[ℂ] Hilbert N
  zero : ∀ v, op 0 v = v
  cont : ∀ v, Tendsto (fun t => op t v) (𝓝 0) (𝓝 v)
  rate : States hn .full → Hilbert N
  diff : ∀ v, HasDerivAt (fun t => op t v.val) (rate v) 0
  commute : ∀ (c : Contraction) t v, op t (c.apply v) = c.apply (op t v)

namespace Motion
variable (A B : Motion hn)

theorem along {l : Filter ℝ} (h : l ≤ 𝓝 0) {w : Hilbert N} {v : ℝ → Hilbert N}
    (hv : Tendsto v l (𝓝 w)) : Tendsto (fun t => A.op t (v t)) l (𝓝 w) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp hv _ (half_pos hε),
    Metric.tendsto_nhds.mp ((A.cont w).mono_left h) _ (half_pos hε)] with t a b
  exact (dist_triangle _ (A.op t w) _).trans_lt (by
    rw [(A.op t).isometry.dist_eq]
    linarith)

theorem slope (v : States hn .full) :
    Tendsto (fun t : ℝ => t⁻¹ • (A.op t v.val - v.val)) (𝓝[≠] 0) (𝓝 (A.rate v)) := by
  simpa only [zero_add,A.zero] using (A.diff v).tendsto_slope_zero

def combine : Motion hn where
  op t := (A.op t).comp (B.op t)
  zero v := by simp [A.zero,B.zero]
  cont v := A.along le_rfl (B.cont v)
  rate v := A.rate v + B.rate v
  diff v := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    refine ((A.slope v).add (A.along nhdsWithin_le_nhds (B.slope v))).congr' ?_
    apply Eventually.of_forall
    intro t
    have es (z : Hilbert N) : A.op t (t⁻¹ • z) = t⁻¹ • A.op t z :=
      ((A.op t).toContinuousLinearMap.restrictScalars ℝ).map_smul _ _
    simp only [LinearIsometry.coe_comp,Function.comp_apply,zero_add,
      A.zero,B.zero,es,map_sub,← smul_add]
    congr 1
    abel
  commute c t v := by simp [A.commute,B.commute]

def backwards : Motion hn where
  op t := A.op (-t)
  zero v := by simp [A.zero]
  cont v := (A.cont v).comp (by simpa using! (continuousAt_id (x := (0:ℝ))).neg.tendsto)
  rate v := -A.rate v
  diff v := by
    simpa [Function.comp_def] using (A.diff v).scomp_of_eq 0 (hasDerivAt_id' (0:ℝ)).neg
      (by simp)
  commute c t v := A.commute c _ v

theorem contract (c : Contraction) (v : States hn .full) :
    ‖A.rate (c.act v)‖ ≤ ‖A.rate v‖ := by
  apply le_of_tendsto_of_tendsto (A.slope (c.act v)).norm (A.slope v).norm
  apply Eventually.of_forall
  intro t
  simp only [norm_smul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  change ‖A.op t (c.apply v.val) - c.apply v.val‖ ≤ _
  rw [A.commute]
  simpa only [Contraction.apply,NNReal.coe_one,one_mul] using
    c.lip.norm_compLp_sub_le c.zero (A.op t v.val) v.val

end Motion
end KSVacuum.Physical
