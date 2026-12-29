import KSVacuum.MicroQuadraticColor

/-!
# Second-order limit of the rooted action by uniform convergence in the path norm
-/

noncomputable section
open Filter Topology Metric Finset MeasureTheory
open scoped Quaternion RealInnerProductSpace unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler
open PW.Micro Haar
variable {N M : ℕ} [NeZero N] [NeZero M]

def curlLine (x : SpatialSite N M) (P : RealPath N M) :=
  coordinate (x,.x) P + coordinate (x + spatialStep .x,.y) P -
    (coordinate (x,.y) P + coordinate (x + spatialStep .y,.x) P)

def quadraticSite (c : ℝ) (P W : RealPath N M) (x : SpatialSite N M) :=
  (2 * (∑ i : Axis, total (squareTrack (coordinate (x,i) W))) +
    c^2 * (2 * total (squareTrack (curlLine x P)))) / c

theorem squareTrack_scale (s : ℝ) (f : RealLine) :
    squareTrack (s • f) = s^2 • squareTrack f := by
  apply ContinuousMap.ext
  intro t
  rw [squareTrack_apply,_root_.smul_apply,_root_.smul_apply,squareTrack_apply,norm_smul,
    mul_pow,Real.norm_eq_abs,sq_abs,smul_eq_mul]

theorem track_limit {f : ℝ → RealLine} {F : RealLine} (h : HasDerivAt f F 0)
    (q : f 0 = 0) :
    Tendsto (fun x : ℝ => x⁻¹^2 * total (squareTrack (f x))) (𝓝[≠] 0)
      (𝓝 (total (squareTrack F))) := by
  have e : Tendsto (fun x : ℝ => x⁻¹ • f x) (𝓝[≠] 0) (𝓝 F) := by
    simpa only [zero_add,q,sub_zero] using h.tendsto_slope_zero
  have d := total.continuous.continuousAt.tendsto.comp
    (squareTrack_smooth.continuous.continuousAt.tendsto.comp e)
  simpa only [Function.comp_def,squareTrack_scale,map_smul,smul_eq_mul] using d

variable {p w : ℝ → RealPath N M} {P W : RealPath N M}

theorem curl_variation (d : HasDerivAt p P 0) (h : p 0 = 1) (x : SpatialSite N M) :
    HasDerivAt (fun t => squarePath x (p t)) (curlLine x P) 0 := by
  have m (e : SpatialEdge N M) : HasDerivAt
      (fun t => coordinate e (p t)) (coordinate e P) 0 :=
    (coordinate e).hasFDerivAt.comp_hasDerivAt 0 d
  have a (e : SpatialEdge N M) : coordinate e 1 = 1 := rfl
  apply (((m (x,.x)).mul (m (x + spatialStep .x,.y))).sub
    ((m (x,.y)).mul (m (x + spatialStep .y,.x)))).congr_deriv
  simp only [h,a,mul_one,one_mul,curlLine]

theorem site_limit (d : HasDerivAt p P 0) (b : HasDerivAt w W 0)
    (h : p 0 = 1) (k : w 0 = 0) (c : ℝ) (x : SpatialSite N M) :
    Tendsto (fun t : ℝ => t⁻¹^2 * siteAction c (p t) (w t) x)
      (𝓝[≠] 0) (𝓝 (quadraticSite c P W x)) := by
  have j (i : Axis) : Tendsto
      (fun t : ℝ => t⁻¹^2 * total (squareTrack (coordinate (x,i) (w t)))) (𝓝[≠] 0)
      (𝓝 (total (squareTrack (coordinate (x,i) W)))) :=
    track_limit ((coordinate (x,i)).hasFDerivAt.comp_hasDerivAt 0 b)
      (by simp only [k,map_zero])
  have g := track_limit (curl_variation d h x) (by rw [h]; exact sub_self (1*1:RealLine))
  have m := (((tendsto_finsetSum univ (fun i _ => j i)).const_mul 2).add
    ((g.const_mul 2).const_mul (c^2))).div_const c
  refine m.congr' (Eventually.of_forall fun t => ?_)
  simp only [siteAction,← Finset.mul_sum]
  ring

end KSVacuum.Physical.MicroEuler
