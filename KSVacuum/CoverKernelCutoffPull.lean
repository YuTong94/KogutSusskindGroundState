import KSVacuum.CoverKernelCutoffInverse
import KSVacuum.CoverKernelCutoffPortion

/-!
# The rooted pullback germ ignores the auxiliary chart radius and clipping
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Perturbed.Variance.Roots

open Filter Topology Metric
open Hessian Hessian.Coordinates Perturbed.Radial
open scoped ContDiff
variable {I : Type} [Fintype I] [DecidableEq I]
  {G : Hessian.Grid (I × Fin 3)} {f : Space I → ℝ}
  {α V c M L R M' L' S : ℝ} {k : ℕ}
  (a : Well G α c M V R L k f) (b : Well G α c M' V S L' k f)
  (r : 0 < R) (s : R ≤ cubeSize V α c M L k)
  (r' : 0 < S) (s' : S ≤ cubeSize V α c M' L' k)

variable {J : Type} (W : J → Fields (I × Fin 3))

include a b r s r' s'

theorem same_pull (i : J ⊕ I) (n : ℕ) :
    pull V α c M R k f W i n =ᶠ[𝓝 0] pull V α c M' S k f W i n := by
  have h : branch R f W = branch S f W := by
    delta branch Coordinates.shifted diagBlock averaged
    rw [same_point a b]
  have u := a.clip_pos r
  have v := b.clip_pos r'
  filter_upwards [same_inverse a b r s r' s',
    truncate_near (I := I) u 0 (by rw [norm_zero]; exact half_pos u),
    truncate_near (I := I) v 0 (by rw [norm_zero]; exact half_pos v)] with x e y z
  simp only [pull,Function.comp_apply,y,z,id_eq,h,e]

end KSVacuum.Perturbed.Variance.Roots
