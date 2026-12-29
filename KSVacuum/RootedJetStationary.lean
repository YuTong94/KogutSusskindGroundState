import KSVacuum.RootedJetCancellation
import KSVacuum.HessianChartImplicitBound

/-!
# Equality of stationary derivatives from equality of energy derivatives
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Perturbed.Variance.Roots

open Haar.Forest.Rect.Jets
variable {E F H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]
  {z : E} {n r m : ℕ} {u v : E → F} {p q : F → H} {f g : E → ℝ}
open Hessian Hessian.Coordinates
variable {I : Type} [Fintype I] {A B : E → (I → ℝ) → ℝ} {x : I → ℝ}
  {G : Hessian.Grid I} {α c M V R L : ℝ} {s : ℕ}

def forceMap (A : E → (I → ℝ) → ℝ) (u : E × (I → ℝ)) := (u.1,jointForce A u)

theorem MatchJet.force_map
    (h : MatchJet (z,x) (n+1) (Function.uncurry A) (Function.uncurry B)) :
    MatchJet (z,x) n (forceMap A) (forceMap B) := by
  have a : MatchJet (z,x) n (jointForce A) (jointForce B) :=
    MatchJet.assemble fun i => h.free_grad i
  exact (MatchJet.same contDiffAt_fst n).prod a

theorem forceMap_injective (w : Well G α c M V R L s (A z))
    (h : ContDiffAt ℝ ∞ (forceMap A) (graph R A z)) :
    Function.Injective (fderiv ℝ (forceMap A) (graph R A z)) := by
  have d : DifferentiableAt ℝ (jointForce A) (graph R A z) :=
    (h.snd).differentiableAt (by simp)
  have t : HasFDerivAt (forceMap A)
      ((ContinuousLinearMap.fst ℝ E (I → ℝ)).prod (fderiv ℝ (jointForce A) (graph R A z)))
      (graph R A z) := hasFDerivAt_fst.prodMk d.hasFDerivAt
  rw [t.fderiv]
  intro u v e
  have l := congrArg Prod.fst e
  change u.1 = v.1 at l
  have r := congrArg Prod.snd e
  change fderiv ℝ (jointForce A) (graph R A z) u = fderiv ℝ (jointForce A) (graph R A z) v at r
  unfold graph at r
  have b := w.graph_lower d le_rfl (u-v)
  rw [Prod.fst_sub,l,sub_self,norm_zero,map_sub,r,sub_self,norm_zero,add_zero,mul_zero] at b
  exact sub_eq_zero.mp (norm_le_zero_iff.mp b)

omit [NormedSpace ℝ E] in
theorem forceMap_equation (w : ∀ᶠ y in 𝓝 z, Well G α c M V R L s (A y)) :
    forceMap A ∘ graph R A =ᶠ[𝓝 z] fun y => (y,(0:I → ℝ)) := by
  filter_upwards [w] with y h
  exact Prod.ext rfl h.stationary

variable [CompleteSpace E]

theorem MatchJet.stationary {G' : Hessian.Grid I} {α' c' M' V' R' L' : ℝ} {s' : ℕ}
    (p : 0 < R) (p' : 0 < R')
    (a : ∀ᶠ y in 𝓝 z, Well G α c M V R L s (A y))
    (b : ∀ᶠ y in 𝓝 z, Well G' α' c' M' V' R' L' s' (B y))
    (u : Coordinates.point R (A z) = x) (v : Coordinates.point R' (B z) = x)
    (h : MatchJet (z,x) (n+1) (Function.uncurry A) (Function.uncurry B)) :
    MatchJet z n (graph R A) (graph R' B) := by
  have l : graph R A z = (z,x) := Prod.ext rfl u
  have r : graph R' B z = (z,x) := Prod.ext rfl v
  have t := h.force_map
  have g : ContDiffAt ℝ ∞ (graph R A) z :=
    contDiffAt_id.prodMk (contDiffAt_infty.mpr
      (smooth_branch p a (fun j => by rw [u]; exact h.left.of_le (by simp))).1)
  have k : ContDiffAt ℝ ∞ (graph R' B) z :=
    contDiffAt_id.prodMk (contDiffAt_infty.mpr
      (smooth_branch p' b (fun j => by rw [v]; exact h.right.of_le (by simp))).1)
  have s : ContDiffAt ℝ ∞ (forceMap A) (graph R A z) := l.symm ▸ t.left
  apply MatchJet.cancel g k (l.trans r.symm) s (forceMap_injective a.self_of_nhds s)
  have f := (MatchJet.same k n).comp (show MatchJet (graph R' B z) n (forceMap B)
    (forceMap A) by rw [r]; exact t.symm)
  apply MatchJet.trans _ f
  exact (MatchJet.same (contDiffAt_id.prodMk (contDiffAt_const (c := (0:I → ℝ)))) n).replacement
    (forceMap_equation a) (forceMap_equation b)

end KSVacuum.Perturbed.Variance.Roots
