import KSVacuum.RectJetLocalLink
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Smooth scalar cutoffs and uniformly controlled reconstructed link families
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Hessian.Cover

namespace Physical
open KSVacuum.Haar KSVacuum.Haar.Forest.Rect Metric
open Filter Topology
variable {δ R C D : ℝ} {n : ℕ}

def window (h : 0 < δ) (p : δ < R) : ContDiffBump (0:ℝ) := ⟨δ,R,h,p⟩

/-- A scalar pointwise cutoff which leaves the inner cube unchanged. -/
def clipped (h : 0 < δ) (p : δ < R) (x : ℝ) := window h p x * x

theorem clip_exact (h : 0 < δ) (p : δ < R) (x : ℝ) (b : ‖x‖ ≤ δ) :
    clipped h p x = x := by
  have y : x ∈ closedBall (0:ℝ) (window h p).rIn := by
    rw [mem_closedBall,dist_zero_right]
    exact b
  rw [clipped,(window h p).one_of_mem_closedBall y,one_mul]

theorem clip_zero (h : 0 < δ) (p : δ < R) (x : ℝ) (b : x ∉ closedBall (0:ℝ) R) :
    clipped h p x = 0 := by
  rw [mem_closedBall] at b
  rw [clipped,(window h p).zero_of_le_dist (le_of_not_ge b),zero_mul]

theorem clip_range (h : 0 < δ) (p : δ < R) (x : ℝ) : ‖clipped h p x‖ ≤ R := by
  by_cases e : x ∈ closedBall (0:ℝ) R
  · rw [mem_closedBall,dist_zero_right] at e
    rw [clipped,norm_mul,Real.norm_eq_abs (window h p x),abs_of_nonneg (window h p).nonneg]
    exact (mul_le_of_le_one_left (norm_nonneg x) (window h p).le_one).trans e
  rw [clip_zero h p x e,norm_zero]
  exact h.le.trans p.le

theorem clip_uniform (n : ℕ) (h : 0 < δ) (p : δ < R) (a : R ≤ 1) :
    ∃ D : ℝ, 1 ≤ D ∧ Jets.Control n (clipped h p) 1 D := by
  have u : ContDiff ℝ n (clipped h p) :=
    ((window h p).contDiff (n:=n)).mul contDiff_id
  refine Jets.eventually_constant (isCompact_closedBall (0:ℝ) R) u
    (fun x => (clip_range h p x).trans a) ?_
  intro x hx
  filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hx] with y hy
  exact (clip_zero h p y hy).trans (clip_zero h p x hx).symm

def composedCost (n : ℕ) (C D : ℝ) :=
  max 1 ((n.factorial:ℝ) * (max 1 C)^n) * D

theorem composed_link {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : F → GroupQ} {g : E → F}
    (h : ∀ x, Jets.At n x g 1 D) (t : ∀ x, Jets.AtLink n (g x) U C) :
    Jets.Link n (U ∘ g) (composedCost n C D) := by
  have u (x : E) : Jets.AtLink n x (U ∘ g) (composedCost n C D) := by
    have v := t x
    have w : ∀ j, j ≤ n → ‖iteratedFDeriv ℝ j (fun z => reprQ (U z)) (g x)‖ ≤ (max 1 C)^n := by
      intro j l
      refine (v.bound j l).trans ?_
      rw [one_mul]
      exact (pow_le_pow_left₀ v.scale (le_max_right _ _) _).trans
        (pow_le_pow_right₀ (le_max_left _ _) l)
    exact ((h x).compose v.smooth (pow_nonneg (zero_le_one.trans (le_max_left _ _)) _) w).unit
      (repr_unit _).le
  exact ⟨contDiff_iff_contDiffAt.mpr fun x => (u x).smooth,zero_le_one,
    (u 0).scale,fun j l x => (u x).bound j l⟩

end Physical

end KSVacuum.Hessian.Cover
