import KSVacuum.MicroBarrierTurn

/-!
# Restriction of smooth ambient data to angular coordinates
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

namespace Barrier
open scoped ContDiff
variable {I : Type} [Fintype I] {G : Point I → ℝ} {s : ℝ} {Y : LinkField I}

def ambient (G : Point I → ℝ) : Profile I := fun s Y => G (embed (s,Y))

omit [Fintype I] in
theorem grad_ambient (G : Point I → ℝ) (e : I) (i : Fin 3) :
    grad e i (ambient G) = ambient (derivative e i G) := by
  funext s Y
  exact derivative_embed G s Y e i

theorem RegularAt.ambient_of_two (h : ContDiffAt ℝ 2 G (embed (s,Y))) :
    RegularAt (ambient G) s Y := by
  refine ⟨(h.differentiableAt (by norm_num)).comp s
    (differentiableAt_id.prodMk (differentiableAt_const (reprQ ∘ Y))),fun e i => ?_⟩
  simp only [ambient,rotate_embed]
  have r : ContDiffAt ℝ 2 (rotate e i (embed (s,Y))) 0 :=
    ((rotate_smooth e i).of_le (by simp : (2:ℕ∞ω) ≤ ∞)).contDiffAt.comp 0
      (contDiffAt_const.prodMk contDiffAt_id)
  refine ContDiffAt.comp 0 ?_ r
  rwa [rotate_zero]

theorem ambient_value (h : ContDiffAt ℝ ∞ G (embed (s,Y))) :
    ContinuousAt (Function.uncurry (ambient G)) (s,Y) :=
  h.continuousAt.comp embed_continuous.continuousAt

theorem SmoothAt.ambient_of_smooth (h : ContDiffAt ℝ ∞ G (embed (s,Y))) :
    SmoothAt (ambient G) s Y := by
  have d := h.of_le (by simp : (2:ℕ∞ω) ≤ ∞)
  refine ⟨RegularAt.ambient_of_two d,?_,ambient_value h,?_,?_,?_⟩
  · filter_upwards [(embed_continuous.tendsto (s,Y)).eventually
      (d.eventually (by simp))] with z hz
    exact RegularAt.ambient_of_two hz
  · have k : ContDiffAt ℝ ∞ (fun z : Point I => deriv (fun t => G (t,z.2)) z.1)
        (embed (s,Y)) := by
      refine smooth_partial (f := fun z t => G (t,z.2)) (t := Prod.fst) ?_ contDiffAt_fst
      exact ContDiffAt.comp (f := fun p : Point I × ℝ => (p.2,p.1.2))
        (embed (s,Y),s) h (contDiffAt_snd.prodMk contDiffAt_fst.snd)
    exact k.continuousAt.comp embed_continuous.continuousAt
  · intro e i
    rw [grad_ambient]
    exact ambient_value (derivative_smooth h e i)
  intro e i
  rw [grad_ambient,grad_ambient]
  exact ambient_value (derivative_smooth (derivative_smooth h e i) e i)

theorem Smooth.ambient {l c : ℝ} {D : Set (LinkField I)} (G : Point I → ℝ)
    (h : ∀ s ∈ Set.Icc l c, ∀ Y ∈ D, ContDiffAt ℝ ∞ G (s,reprQ ∘ Y)) :
    Smooth l c D (fun s Y => G (s,reprQ ∘ Y)) :=
  fun s hs Y hy => SmoothAt.ambient_of_smooth (h s hs Y hy)

end Barrier

end KSVacuum.Physical.PW.Micro
