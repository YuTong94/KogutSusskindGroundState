import KSVacuum.CoverKernelAlgebra
import KSVacuum.CoverKernelRoot

/-!
# The resolvent identity and continuity of the cover kernel along every pencil path
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Hessian.Cover

variable {X I : Type} {G : Grid X} {A B : X → X → ℝ} {α C D P : ℝ}
open Filter Topology
variable {J : X → X → ℝ} {E a b u v : ℝ}

theorem difference (h : Rows G α C A) (k : Rows G α D B) (l : Rows G α E J)
    (m : comp B (affine A unit a b) = unit)
    (n : comp (affine A unit u v) J = unit) :
    Rows G α (D*(|u-a| * C + |v-b| * 1)*E) (B-J) := by
  have i := Rows.unit_rows G h.rate
  have y := h.affine_rows i u v
  have z := h.affine_rows i a b
  have e : affine A unit (u-a) (v-b) = affine A unit u v - affine A unit a b := by
    ext x w
    simp only [affine,Pi.sub_apply]
    ring
  have t := (k.product (h.affine_rows i (u-a) (v-b))).product l
  rw [e,k.comp_sub y z,(k.product y).sub_comp (k.product z) l,k.assoc y l,n,
    comp_unit,m,unit_comp] at t
  exact t

variable {K : ℝ → X → X → ℝ} {f g : ℝ → ℝ}
theorem continuous_pencil (h : Rows G α C A)
    (k : ∀ t ∈ Set.Icc (0:ℝ) 1, Rows G α D (K t)) (r : Path f g)
    (m : ∀ t ∈ Set.Icc (0:ℝ) 1, comp (K t) (affine A unit (f t) (g t)) = unit)
    (n : ∀ t ∈ Set.Icc (0:ℝ) 1, comp (affine A unit (f t) (g t)) (K t) = unit)
    (x y : X) :
    ContinuousOn (fun t => K t x y) (Set.uIcc (0:ℝ) 1) := by
  rw [Set.uIcc_of_le zero_le_one]
  intro t ht
  let F (s : ℝ) := D * (|f t - f s| * C + |g t - g s| * 1) * D
  have a : Tendsto F (𝓝[Set.Icc (0:ℝ) 1] t) (𝓝 0) := by
    have p : Continuous F :=
      (continuous_const.mul (((continuous_const.sub r.left).abs.mul continuous_const).add
        ((continuous_const.sub r.right).abs.mul continuous_const))).mul continuous_const
    have e : F t = 0 := by simp [F]
    rw [← e]
    exact p.continuousWithinAt
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ a
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [Real.dist_eq]
  exact (difference h (k s hs) (k t ht) (m s hs) (n t ht)).absolute x y

end KSVacuum.Hessian.Cover
