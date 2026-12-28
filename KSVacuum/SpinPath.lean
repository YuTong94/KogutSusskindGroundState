import KSVacuum.FacePolynomial
import KSVacuum.TrialPlane

/-!
# Applying the low-level comparison to the polynomial spin cutoff

The magnetic operator raises the cutoff by at most one unit of twice-spin.
No such claim is needed for the winding term, which vanishes at the endpoint.
-/

noncomputable section
open MeasureTheory Finset
open scoped InnerProductSpace
namespace KSVacuum.Physical.Poly
open Haar Test

variable {N m n : ℕ} (hn : 0 < N) (hm : 1 < m) (hN : 2 ≤ N)

def magneticWave : Functions N :=
  (2*(N:ℂ)^2) • ∑ v : Sites N, ((2:ℂ) • (1 : Functions N) - (2:ℂ) • character hn (liftSite v))

theorem magnetic_eval (U : Config N) : magneticWave hn U = (mag hn U:ℂ) := by
  simp [magneticWave,mag,magnetic,fundTrace,character_eval]
  exact Or.inl (mul_comm _ _)

include hN in
theorem magnetic_mem : magneticWave hn ∈ cut N 1 := by
  apply Submodule.smul_mem
  exact (cut N 1).sum_mem fun _ _ => (cut N 1).sub_mem
    (Submodule.smul_mem _ _ (one_mem _ _)) (Submodule.smul_mem _ _ (character_mem hn hN _))

theorem magnetic_product (f : Functions N) :
    magneticOp hn (wave N f) = wave N (magneticWave hn * f) := by
  let F : Multiplier (Config N) (8*(N:ℝ)^4) :=
    ⟨mag hn,mag_measurable hn,fun z =>
      (abs_of_nonneg (mag_bounds hn z).1).le.trans (mag_bounds hn z).2⟩
  apply Lp.ext
  filter_upwards [F.value (wave N f),wave_value (magneticWave hn * f),wave_value f]
    with U he hf hg
  change F.act (wave N f) U = _
  rw [he,hf,hg,mul_apply,magnetic_eval]

include hN in
theorem magnetic_step {v : Hilbert N} (hv : v ∈ space N n) :
    magneticOp hn v ∈ space N (n+1) := by
  obtain ⟨f,hf,rfl⟩ := hv
  change magneticOp hn (wave N f) ∈ _
  rw [magnetic_product,mul_comm]
  exact of_cut (cut_mul hf (magnetic_mem hn hN))

include hN in
theorem endpoint_step (x : ℝ) {v : Hilbert N} (hv : v ∈ space N n) :
    multiplier hn hm x 0 v ∈ space N (n+1) := by
  rw [multiplier_apply,Complex.ofReal_zero,zero_smul,add_zero]
  exact Submodule.smul_mem _ _ (magnetic_step hn hN hv)

def trials (h : 1 ≤ n) : Trials (embed hn .physical n) hN where
  c := ⟨(constant hn).val,of_cut (one_mem _ _),(constant hn).property⟩
  l := ⟨(loop hn hN).val,of_cut (cut_mono h (face_mem hn hN)),(loop hn hN).property⟩
  constant_eq := rfl
  loop_eq := rfl

variable {hm} {X g ν x₀ x u : ℝ}

theorem concrete_path (s : Size N) (p : PathBound hm X g)
    (h : 1 ≤ n) (hx₀ : 0 < x₀) (hν : 0 < ν) (hν' : ν ≤ 1)
    (hJ : budget N x₀ + 3*X/2 ≤ threshold N x₀ ((n:ℝ)/2) (compressionError g ν))
    (hx : x₀ ≤ x) (hx' : x ≤ X) (hu : 0 ≤ u) (hu' : u ≤ 1) (path : u = 1 ∨ x = X) :
    g/2 ≤ Variational.gap (energy (embed s.pos .physical n) hm x u) :=
  common_space (hN := by have := s.four; omega) s p (spin_bound s.pos .physical n) (trials s.pos (by have := s.four; omega) h)
    hx₀ hν hν' hJ hx hx' hu hu' path

end KSVacuum.Physical.Poly
