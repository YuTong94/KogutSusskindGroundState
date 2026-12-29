import KSVacuum.VarianceRootLabelledMap

/-!
# An extensive gradient rooted at its distinguished derivative, with one change of anchor
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Perturbed.Variance.Roots

open Hessian Hessian.Coordinates
variable {I A J : Type} [Fintype A]
  {G : Hessian.Grid I} {c : A → I} {i j k : I} {M N T : Set I} {x : A → ℝ}
  {α β γ B C D V L : ℝ} {s n r : ℕ} {f g : (A → ℝ) → ℝ}
variable (p : 0 < β) (l : 2*β < α)

include p l

theorem move_mark (b : 0 ≤ B) {t : ℝ} (z : t ≤ B * attenuate G α i j)
    (a : t ≤ B * attenuate G α i k) :
    t ≤ B * attenuate G (α-2*β) j i * attenuate G β j k := by
  rw [mul_assoc,attenuate_symm G _ j i,attenuate,attenuate,← exp_add]
  have u := G.tri j i k
  rw [G.flip j i] at u
  rcases le_total (G.d i j) (G.d i k) with y|y
  · apply a.trans
    apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) b
    linarith only [mul_le_mul_of_nonneg_left u p.le,
      mul_nonneg (by linarith : 0 ≤ α-β) (sub_nonneg.mpr y)]
  apply z.trans
  apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) b
  linarith only [mul_le_mul_of_nonneg_left u p.le,mul_le_mul_of_nonneg_left y p.le]

theorem Labelled.reanchor (h : Labelled G c α n B x i M f) (a : j ∈ M) :
    Labelled G c β n (B * attenuate G (α-2*β) j i) x j M f := by
  have m := h.pin a
  have v := mul_nonneg h.price (attenuate_pos G (α-2*β) j i).le
  refine ⟨⟨h.smooth,v,?_,?_⟩,?_⟩
  · intro r e u
    apply (m.bound _ e u).trans
    rw [attenuate_symm G _ j i]
    exact mul_le_mul_of_nonneg_left (attenuate_mono G (by linarith) _ _) h.price
  · intro r e u d
    exact move_mark p l h.price (m.bound _ e u) (h.leg e u d)
  intro k hk r e u
  exact move_mark p l h.price (m.bound _ e u) (h.mark _ hk _ e u)

variable [Fintype J] {F : J → (A → ℝ) → ℝ}

omit p l in
theorem sum_gradient (h : ∀ j, ContDiffAt ℝ ∞ (F j) x) (i : A) :
    grad i (fun y => ∑ j, F j y) =ᶠ[𝓝 x] fun y => ∑ j, grad i (F j) y := by
  have t : ∀ᶠ y in 𝓝 x, ∀ j, DifferentiableAt ℝ (F j) y := by
    apply eventually_all.mpr
    intro j
    filter_upwards [((h j).of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)).eventually (by simp)]
      with y hy using hy.differentiableAt (by simp)
  filter_upwards [t] with y hy
  have d := HasFDerivAt.fun_sum (u := univ) fun j _ => (hy j).hasFDerivAt
  simp only [grad,d.fderiv,_root_.sum_apply]

variable [Fintype I] {ρ : J → I}

theorem Packed.gradient (a : Packed G ρ V D s) (b : 0 ≤ B)
    (h : ∀ j, Labelled G c α (n+1) B x (ρ j) M (F j)) (k : A) :
    Labelled G c β n (B * packedShellPrice V D (α-2*β) s) x (c k) M
      (grad k (fun y => ∑ j, F j y)) := by
  apply Labelled.congr _ (sum_gradient (fun j => (h j).smooth) k)
  apply a.fold (F := fun j => grad k (F j)) (sub_pos.mpr l) b
  intro j
  exact (((h j).derivative k).reanchor p l (Set.mem_insert ..)).forget (Set.subset_insert ..)

end KSVacuum.Perturbed.Variance.Roots
