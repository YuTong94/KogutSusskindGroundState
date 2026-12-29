import KSVacuum.VarianceRootJointCost
import KSVacuum.VarianceRootMorse

/-!
# Moving the radial Hessian along the smooth stationary branch
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Perturbed.Variance.Roots

open Hessian Hessian.Coordinates
variable {E F H Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {z : E} {n r : ℕ}
  {u v : E → F} {p : E → H} {f g : E → ℝ}
  {K L M : ℕ → ℝ} {A B C D : ℝ}
variable {I : Type} [Fintype I] {x : I → ℝ} {T : E → (I → ℝ) → ℝ}


structure MixedChart (G : Hessian.Grid I) (A α c U V R D : ℝ) (k : ℕ)
    (K L : ℕ → ℝ) (T : E → (I → ℝ) → ℝ) : Prop where
  radius : 0 < R
  small : R ≤ cubeSize V α c U D k
  well : ∀ y ∈ ball 0 A, Well G α c U V R D k (T y)
  branch : ∀ y ∈ ball 0 A, Costed L y (fun z => Coordinates.point R (T z))
  source : ∀ y ∈ ball 0 A, ∀ w ∈ closedBall 0 R, ∀ n, ForceCost n T.uncurry (y,w) (K n)


variable {G : Hessian.Grid I} {k : ℕ} {V α c U R : ℝ}
  (a : MixedChart G A α c U V R D k K L T)
  (e : z ∈ ball 0 A) (b : x ∈ ball 0 (R/2)) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)

namespace MixedChart

def shiftPath (R : ℝ) (T : E → (I → ℝ) → ℝ) (y : E × (I → ℝ)) (t : ℝ) :=
  (y.1,Coordinates.point R (T y.1) + t • y.2)

def shiftCost (A R : ℝ) (L : ℕ → ℝ) (n : ℕ) := max (max A 1) (L n + 1 * max (R/2) 1)

def averageCost (A R : ℝ) (K L : ℕ → ℝ) (n : ℕ) :=
  2 * mixedComp (fun m => K (m+1)) (shiftCost A R L) n

include a e b ht in
theorem along :
    Coordinates.point R (T z) + t • x ∈ closedBall 0 R :=
  in_cube (a.well _ e).half ((a.well _ e).averaged_family.along (ball_subset_closedBall b) ht)

include a e b ht in
theorem shift :
    Costed (shiftCost A R L) (z,x) (fun y => shiftPath R T y t) := by
  have v := (Costed.ident (mem_ball_zero_iff.mp e).le).first x
  have w := (Costed.ident (mem_ball_zero_iff.mp b).le).second z
  exact v.prod (((a.branch z e).first x).add (w.smul t (by rw [abs_of_nonneg ht.1]; exact ht.2)))

include a in
theorem smooth_weight :
    IntegrableFamily ((ball (0:E) A) ×ˢ (ball (0:I → ℝ) (R/2)))
      (fun y t => linear (Hessian.weight t • matrix (T y.1) (Coordinates.point R (T y.1)+t • y.2))) := by
  rintro ⟨y,w⟩ ⟨hy,hw⟩ t ht
  have d : ContDiffAt ℝ ∞ (Function.uncurry (shiftPath R T)) ((y,w),t) :=
    (contDiffAt_fst.comp ((y,w),t) contDiffAt_fst).prodMk
      (((a.branch y hy).first w).smooth.comp ((y,w),t) contDiffAt_fst |>.add
        (contDiffAt_snd.smul (contDiffAt_snd.comp ((y,w),t) contDiffAt_fst)))
  have q := cost_joint_matrix (a.source _ hy _ (a.along hy hw ht))
  simp only [op_scale]
  exact (show ContDiffAt ℝ ∞ (fun p : (E × (I → ℝ)) × ℝ => Hessian.weight p.2) ((y,w),t)
      from by unfold Hessian.weight; fun_prop).smul (q.smooth.comp (f := Function.uncurry (shiftPath R T)) ((y,w),t) d)

include a e b in
theorem average :
    Costed (averageCost A R K L) (z,x) (fun y => linear (averaged R (T y.1) y.2)) := by
  apply cost_integral
    (U := fun y : E × (I → ℝ) => weighted (fun w => matrix (T y.1) (Coordinates.point R (T y.1)+w)) y.2)
    (isOpen_ball.prod isOpen_ball) ⟨e,b⟩ a.smooth_weight
  intro t ht
  have q := (a.shift e b ht).comp (cost_joint_matrix (a.source z e _ (a.along e b ht)))
  have v := weight_range ht
  simp only [weighted,op_scale]
  exact q.smul _ (by rw [abs_of_nonneg v.1]; exact v.2)

end MixedChart

end KSVacuum.Perturbed.Variance.Roots
