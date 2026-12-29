import KSVacuum.MicroBarrierCutoff
import KSVacuum.MicroBarrierResidual

/-!
# An everywhere regular logarithm with the prescribed interior germ
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

namespace Barrier
variable {I : Type} [Fintype I] {A Y : LinkField I} {R T S s l c : ℝ} {L U : Profile I}

def extend (A : LinkField I) (R S : ℝ) (L : Profile I) : Profile I :=
  fun t X => cutoff A R ((R+S)/2) X * L t X

variable (hr : 0 < R) (w : R < S) (u : S ≤ π)
include hr w u

theorem extend_local (L : Profile I) (s : ℝ) (h : Y ∈ balls A R) :
    LocalEq (extend A R S L) L s Y := by
  have d : ∀ᶠ Z in 𝓝 Y, Z ∈ balls A R := (balls_open A R).mem_nhds h
  filter_upwards [(continuous_snd.tendsto (s,Y)).eventually d] with z hz
  change cutoff A R ((R+S)/2) z.2 * L z.1 z.2 = _
  rw [cutoff_inside hr (by linarith : R < (R+S)/2) (by linarith) hz,one_mul]
  rfl

theorem extend_zero (L : Profile I) (s : ℝ) (h : Y ∉ balls A S) :
    LocalEq (extend A R S L) (fun _ _ => 0) s Y := by
  rw [balls_iff] at h
  push Not at h
  obtain ⟨e,he⟩ := h
  have d : Continuous (fun z : ℝ × LinkField I => geodesic (A e) (z.2 e)) :=
    (continuous_first geodesic_continuous (A e)).comp ((continuous_apply e).comp continuous_snd)
  filter_upwards [(d.tendsto (s,Y)).eventually (lt_mem_nhds (show (R+S)/2 <
    geodesic (A e) (Y e) by linarith))] with z hz
  have v : z.2 ∉ balls A ((R+S)/2) := fun t => (balls_iff.mp t e).not_ge (le_of_lt hz)
  change cutoff A R ((R+S)/2) z.2 * L z.1 z.2 = 0
  rw [cutoff_outside hr (by linarith : R < (R+S)/2) (by linarith) v,zero_mul]

theorem Smooth.extend (h : Smooth l c (balls A S) L) :
    Smooth l c Set.univ (extend A R S L) := by
  intro t ht X _
  by_cases v : X ∈ balls A S
  · exact (cutoff_smooth A R ((R+S)/2) t X).mul (h t ht X v)
  exact (SmoothAt.const 0).congr (extend_zero hr w u L t v)

omit hr w u

omit [Fintype I] in
theorem LocalEq.grad_at (h : LocalEq U L s Y) (e : I) (i : Fin 3) :
    diff e i (U s) Y = diff e i (L s) Y := h.grad_eq e i

theorem LocalEq.lap (h : LocalEq U L s Y) : fieldLap (U s) Y = fieldLap (L s) Y := by
  rw [lap_jet,lap_jet]
  exact sum_congr rfl fun e _ => sum_congr rfl fun i _ => (h.grad e i).grad_eq e i

theorem LocalEq.residual_eq (h : LocalEq U L s Y) (a : ℝ) (V : LinkField I → ℝ) :
    residual a V U s Y = residual a V L s Y := by
  simp only [residual,h.speed_eq,h.lap,pairing,pairAt,h.grad_at]

end Barrier

end KSVacuum.Physical.PW.Micro
