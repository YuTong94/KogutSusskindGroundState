import KSVacuum.VarianceSymmetryOutputs

/-!
# Exact scaling of the Gaussian term and the rooted scalar on a common large period
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

variable {k N M T n m l N' M' T' n' m' l' : ℕ}
variable {P : Mesh k N M T n m l} {Q : Mesh k N' M' T' n' m' l'}

namespace MeshTiling
variable (h : MeshTiling P Q)

variable [NeZero N] [NeZero M] [NeZero T] [NeZero n] [NeZero m] [NeZero l]
variable [NeZero N'] [NeZero M'] [NeZero T'] [NeZero n'] [NeZero m'] [NeZero l']
open Atlas TreeChart TreeChart.Series
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow
variable {d X Y : ℕ} {g f : Uneven.AxisMap d} {c B β γ α J A : ℝ}
    {D : Responses g f c} {G : Entries} (w : Window k)
variable (q₁ : g.Repeats N X) (q₂ : f.Repeats M Y)
    (grid : CompleteGrid g f c B β) (hc : 0 < c) (g₀ : RepeatingClassical N M T G)
variable (s₀ : Series.Admissible G α A) (p : 0 < α) (lγ : 0 < γ)
    (cells : Assignment D γ J (8192*B))
variable (t : ClassicalSymmetry G) (bB : 0 < B) (g₁ : RepeatingLower N M T G)
attribute [local irreducible] totalCost supplementCost forceLimit tolerance
attribute [local irreducible] freeRadius curvatureLimit zLimit cubeRadius chargeWidth
include q₁ q₂ grid hc g₀ s₀ p lγ cells t bB g₁

theorem orbit_cubic (size : FitsWindow n' m' l' (depthAt w α A γ J B))
    (z : ℝ) (x y : Vert n' m' l') (e : h.parent.vertex x = h.parent.vertex y) :
    Q.parentCubic w α A γ J B D G 1 z x = Q.parentCubic w α A γ J B D G 1 z y := by
  have a : h.parent.vertex (y-x) = 0 := by rw [h.parent.vertex_sub,e,sub_self]
  have b : x + (y-x) = y := by abel
  unfold parentCubic
  refine sum_congr rfl fun j hj => congrArg (fun r => z^j*r) ?_
  have u := h.deck_parentCoefficient w 1 (y-x) a q₁ q₂ grid hc g₀ s₀ p lγ cells t bB
    (trivial n' m' l') size (curvatureLimit_pos bB w α A γ J).le g₁ x j
    (by rw [mem_range] at hj; omega)
  rw [b] at u
  exact u

variable {N'' M'' T'' n'' m'' l'' : ℕ}
    {R : Mesh k N'' M'' T'' n'' m'' l''}
    [NeZero N''] [NeZero M''] [NeZero T''] [NeZero n''] [NeZero m''] [NeZero l'']

theorem repeated_scale (size : FitsWindow n m l (depthAt w α A γ J B)) (s : MeshTiling Q R)
    (z : ℝ) :
    Q.repeatedScalar R w α A γ J B D G z = h.degree * P.repeatedScalar R w α A γ J B D G z := by
  let t₀ := h.trans s
  let F := R.parentCubic w α A γ J B D G 1 z
  have c (x : Vert n' m' l') :
      F (project n'' m'' l'' (root x)) = F (project n'' m'' l'' (root (h.parent.vertex x))) := by
    apply t₀.orbit_cubic w q₁ q₂ grid hc g₀ s₀ p lγ cells t bB g₁ (t₀.parent.fits size)
    rw [t₀.parent.vertex_project,t₀.parent.vertex_project,root_projects]
    exact (h.parent.vertex_project (root x)).symm.trans (congrArg _ (root_projects x))
  have r : ∑ x : Vert n' m' l', F (project n'' m'' l'' (root x)) =
      h.degree * ∑ y : Vert n m l, F (project n'' m'' l'' (root y)) :=
    (sum_congr rfl (fun x _ => c x)).trans
      (h.parent_sum (fun y => F (project n'' m'' l'' (root y))))
  unfold repeatedScalar
  unfold F at r
  rw [r,h.degree_scalar]
  ring

end MeshTiling

end KSVacuum.Haar.Forest.Rect.Mesh
