import KSVacuum.WeakTerminalIntegrand

/-!
# The exact conditional integral at fixed closure
-/

noncomputable section
open Finset MeasureTheory Real
open scoped Quaternion Classical
namespace KSVacuum.Weak.TerminalChart

open Haar Physical Coordinates
variable {L n : ℕ} (hl : 0 < L) (hn : 0 < n)

variable {M : ℕ} (r : Plan L M) {x J δ α b d : ℝ} (D : RestrictedAction (Bond L n) x J)
  (fg : ∀ U g, act hl U g ∈ D.good ↔ U ∈ D.good) (recog : Recognized hl D b)

include fg recog

theorem integrate_chart (Ω : GroupQ) (h : Atlas.LinkBox d) (s : 3*d ≤ 1)
    (a : domain hl r (finRotate n) (twist Ω) b x ⊆ cube hl d) :
    (∫ v, sample hl r D δ α (assemble hl Ω v) ∂ValuesLaw hl n) =
      exp (-logScale L n) * ∫ z, restricted (domain hl r (finRotate n) (twist Ω) b x)
        (chartAction hl r α δ x (actionOn hl D Ω)) z := by
  let f := restricted (domain hl r (finRotate n) (twist Ω) b x)
    (chartAction hl r α δ x (actionOn hl D Ω))
  have w : ∀ z, z ∉ cube hl d → f z = 0 :=
    fun _ hz => Set.indicator_of_notMem (mt (fun t => a t) hz) _
  rw [integrate_rotations hl h _ (sample_section_meas hl r D Ω)
    (sample_support hl r D fg recog Ω h a),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume) w,← integral_const_mul]
  exact setIntegral_congr_fun (cube_meas hl d) fun z hz =>
    weight_chart hl r D fg recog Ω h s z hz

include hn in
theorem integrated (hx : 0 < x) (hd : 0 < δ) (ha : 0 ≤ α) (h : Atlas.LinkBox d) (s : 3*d ≤ 1)
    (a : ∀ Ω, domain hl r (finRotate n) (twist Ω) b x ⊆ cube hl d) :
    (∫ U in passes hl r x, D.density U * Terminal.tilt hl r δ x α U
      ∂product probability (Bond L n)) =
    exp (-logScale L n) * average (fun Ω => restricted (domain hl r (finRotate n) (twist Ω) b x)
      (chartAction hl r α δ x (actionOn hl D Ω))) := by
  rw [disintegrate hl hn r D hx hd ha,average,← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun Ω =>
    integrate_chart hl r D fg recog Ω h s (a Ω))

end KSVacuum.Weak.TerminalChart
