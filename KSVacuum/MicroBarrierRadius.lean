import KSVacuum.MicroHeatMetric
import KSVacuum.MicroHeatRealPart
import KSVacuum.MicroBarrierAmbient

/-!
# A smooth radial coordinate for the stopped product barrier
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

namespace Barrier
open scoped ContDiff RealInnerProductSpace
open Quadrature.Hopf

/-- In the barrier only, replace the squared radius by the smooth chord
coordinate `1 - cos(r/2)`. This permits a global test through the cut locus.
The open ball and the endpoint condition still use the manuscript distance. -/
def radial (r : ℝ) := 1 - cos (r/2)

theorem radial_strict {r R : ℝ} (hr : 0 ≤ r) (hR : R ≤ 2*π) (h : r < R) :
    radial r < radial R :=
  sub_lt_sub_left (cos_lt_cos_of_nonneg_of_le_pi (by positivity : 0 ≤ r/2)
    (by linarith : R/2 ≤ π) (by linarith)) _

theorem radial_mono {r R : ℝ} (hr : 0 ≤ r) (hR : R ≤ 2*π) (h : r ≤ R) :
    radial r ≤ radial R :=
  sub_le_sub_left (cos_le_cos_of_nonneg_of_le_pi (by positivity : 0 ≤ r/2)
    (by linarith : R/2 ≤ π) (by linarith)) _

theorem radial_pos {R : ℝ} (h : 0 < R) (u : R ≤ π) : 0 < radial R := by
  have w := radial_strict le_rfl (by linarith : R ≤ 2*π) h
  simpa only [radial,zero_div,cos_zero,sub_self] using w

theorem radial_half {r R : ℝ} (hr : 0 ≤ r) (hR : R ≤ π) (h : r ≤ R/64) :
    radial r ≤ radial R / 2 := by
  refine (radial_mono hr (by linarith : R/2 ≤ 2*π) (by linarith)).trans ?_
  unfold radial
  have d := cos_nonneg_of_mem_Icc (show R/2/2 ∈ Set.Icc (-(π/2)) (π/2) from
    ⟨by linarith [pi_pos],by linarith [pi_pos]⟩)
  have e : cos (R/2) = 2*cos (R/2/2)^2 - 1 := by
    simpa only [show 2*(R/2/2) = R/2 by ring] using cos_two_mul (R/2/2)
  nlinarith [mul_nonneg d (sub_nonneg.mpr (cos_le_one (R/2/2)))]

variable {I : Type}

def height (A : LinkField I) (e : I) (Y : LinkField I) := 1 - realPart (A e) (Y e)

theorem real_cos (p q : GroupQ) : realPart p q = cos (geodesic p q/2) := by
  rw [geodesic_comm,geodesic,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),classAngle_cos]
  rfl

theorem height_eq (A : LinkField I) (e : I) (Y : LinkField I) :
    height A e Y = radial (geodesic (A e) (Y e)) := by rw [height,real_cos,radial]

theorem height_nonneg (A : LinkField I) (e : I) (Y : LinkField I) :
    0 ≤ height A e Y := by
  rw [height_eq,radial]
  exact sub_nonneg.mpr (cos_le_one _)

def chord (A : LinkField I) (e : I) (z : Point I) :=
  1 - ⟪z.2 e,reprQ (A e)⟫

theorem chord_height (A : LinkField I) (e : I) (t : ℝ) (Y : LinkField I) :
    chord A e (embed (t,Y)) = height A e Y := by
  rw [height,realPart,a,map_mul,Forest.Rect.inv_repr,chord,Quaternion.inner_def]
  rfl

theorem chord_smooth [Fintype I] (A : LinkField I) (e : I) :
    ContDiff ℝ ∞ (chord A e) :=
  contDiff_const.sub ((contDiff_pi.mp contDiff_snd e).inner ℝ contDiff_const)

theorem height_smooth [Fintype I] (A : LinkField I) (e : I) (s : ℝ) (Y : LinkField I) :
    SmoothAt (fun _ => height A e) s Y := by
  have h : ambient (chord A e) = fun _ => height A e :=
    funext fun t => funext fun X => chord_height A e t X
  rw [← h]
  exact SmoothAt.ambient_of_smooth (chord_smooth A e).contDiffAt

end Barrier

end KSVacuum.Physical.PW.Micro
