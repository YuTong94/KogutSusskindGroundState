import KSVacuum.MicroBarrierSmooth

/-!
# Smooth coordinate flows in the ambient quaternion space
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

namespace Barrier
open scoped ContDiff
variable {I : Type} [Fintype I]

abbrev Point (I : Type) := ℝ × (I → ℍ)

def embed (p : ℝ × LinkField I) : Point I := (p.1,reprQ ∘ p.2)

def rotate (e : I) (i : Fin 3) (x : Point I) (t : ℝ) : Point I :=
  (x.1,fun j => if j = e then NormedSpace.exp (t • Atlas.gen i) * x.2 j else x.2 j)

omit [Fintype I] in
@[simp] theorem rotate_zero (e : I) (i : Fin 3) (x : Point I) : rotate e i x 0 = x := by
  simp [rotate,NormedSpace.exp_zero]

omit [Fintype I] in
theorem rotate_embed (e : I) (i : Fin 3) (s t : ℝ) (Y : LinkField I) :
    embed (s,turnAt e i t Y) = rotate e i (embed (s,Y)) t := by
  refine Prod.ext rfl (funext fun j => ?_)
  by_cases h : j = e
  · subst j
    simp only [rotate,embed,Function.comp_apply,ite_true,turnAt_self,turn_repr]
  simp only [rotate,embed,Function.comp_apply,ite_eq_right h,turnAt_other h]

omit [Fintype I] in
theorem embed_continuous : Continuous (embed (I := I)) :=
  continuous_fst.prodMk (continuous_pi fun e =>
    (show Continuous reprQ from continuous_subtypeVal).comp
      ((continuous_apply e).comp continuous_snd))

theorem rotate_smooth (e : I) (i : Fin 3) :
    ContDiff ℝ ∞ (Function.uncurry (rotate e i)) := by
  refine contDiff_fst.fst.prodMk (contDiff_pi.mpr fun j => ?_)
  have c : ContDiff ℝ ∞ (fun p : Point I × ℝ => p.1.2 j) :=
    contDiff_pi.mp contDiff_fst.snd j
  change ContDiff ℝ ∞ (fun p : Point I × ℝ =>
    if j = e then NormedSpace.exp (p.2 • Atlas.gen i) * p.1.2 j else p.1.2 j)
  split_ifs
  · have a : ContDiff ℝ ∞ (NormedSpace.exp : ℍ → ℍ) :=
      contDiff_iff_contDiffAt.mpr fun x => (NormedSpace.exp_analytic x).contDiffAt
    exact (a.comp (contDiff_snd.smul contDiff_const)).mul c
  exact c

theorem smooth_partial {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ → ℝ} {t : E → ℝ} {x : E}
    (h : ContDiffAt ℝ ∞ (Function.uncurry f) (x,t x))
    (q : ContDiffAt ℝ ∞ t x) :
    ContDiffAt ℝ ∞ (fun y => deriv (f y) (t y)) x :=
  (h.fderiv q le_rfl).clm_apply (contDiffAt_const (c := (1:ℝ)))

def derivative (e : I) (i : Fin 3) (G : Point I → ℝ) (x : Point I) :=
  deriv (fun t => G (rotate e i x t)) 0

theorem derivative_smooth {G : Point I → ℝ} {x : Point I}
    (h : ContDiffAt ℝ ∞ G x) (e : I) (i : Fin 3) :
    ContDiffAt ℝ ∞ (derivative e i G) x := by
  refine smooth_partial (f := fun y t => G (rotate e i y t)) (t := fun _ => 0)
    ?_ contDiffAt_const
  refine ContDiffAt.comp _ ?_ (rotate_smooth e i).contDiffAt
  simpa only [Function.uncurry,rotate_zero] using h

omit [Fintype I] in
theorem derivative_embed (G : Point I → ℝ) (s : ℝ) (Y : LinkField I) (e : I) (i : Fin 3) :
    diff e i (fun Z => G (embed (s,Z))) Y = derivative e i G (embed (s,Y)) := by
  simp only [diff,rotate_embed,derivative]
end Barrier

end KSVacuum.Physical.PW.Micro
