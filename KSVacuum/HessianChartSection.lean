import KSVacuum.HessianChartFrame

/-!
# Free derivatives as restrictions of derivatives in joint parent and free coordinates
-/

noncomputable section
open Filter Topology
open scoped ContDiff Classical
namespace KSVacuum.Hessian.Coordinates

open Finset Cube.Matrix
variable {I : Type} [Fintype I] {f : (I → ℝ) → ℝ} {x : I → ℝ}
variable {r : ℕ} (G : Grid I) (j : Fin r → I)
open Real
variable {α β B C V : ℝ} {s : ℕ} {K L : (Fin r → I) → ℝ}
open Metric Haar.Forest.Rect
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : E × (I → ℝ) → ℝ} {u v : E} {R : ℝ}

theorem slice (h : ContDiffAt ℝ r F (u,x)) :
    entry (fun y => F (u,y)) x j =
      iteratedFDeriv ℝ r F (u,x) (fun a => (0,axis (j a))) := by
  let T := ContinuousLinearMap.inr ℝ E (I → ℝ)
  let f := fun t => F ((u,0) + t)
  have e : (fun y => F (u,y)) = f ∘ T := by
    ext y
    simp [f,T,Prod.mk_add_mk]
  have t : ContDiffAt ℝ r f (T x) := by
    refine ContDiffAt.comp (g := F) (f := fun z => (u,0)+z) _ ?_
      (contDiffAt_const.add contDiffAt_id)
    simpa [T,Prod.mk_add_mk] using h
  rw [entry,e,Jets.compose_right T t,ContinuousMultilinearMap.compContinuousLinearMap_apply]
  simp only [f,T,iteratedFDeriv_comp_add_left,ContinuousLinearMap.inr_apply,Prod.mk_add_mk,
    add_zero,zero_add]

theorem slice_diff (a : ContDiffAt ℝ r F (u,x)) (b : ContDiffAt ℝ r F (v,x)) :
    |entry (fun y => F (u,y)) x j - entry (fun y => F (v,y)) x j| ≤
      ‖iteratedFDeriv ℝ r F (u,x) - iteratedFDeriv ℝ r F (v,x)‖ := by
  let t := iteratedFDeriv ℝ r F (u,x) - iteratedFDeriv ℝ r F (v,x)
  rw [slice j a,slice j b,← Real.norm_eq_abs]
  refine (t.le_opNorm (fun a => ((0:E),axis (j a)))).trans ?_
  refine mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀
    (fun _ _ => norm_nonneg _) fun i _ => ?_)
  rw [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)]
  exact axis_norm _

theorem slice_variation {S : Set E} (s : Convex ℝ S) (hu : u ∈ S) (hv : v ∈ S)
    (h : ∀ z ∈ S, ContDiffAt ℝ (↑(r+1 : ℕ)) F (z,x))
    (b : ∀ z ∈ S, ‖iteratedFDeriv ℝ (r+1) F (z,x)‖ ≤ B) :
    |entry (fun y => F (u,y)) x j - entry (fun y => F (v,y)) x j| ≤ B * ‖u-v‖ := by
  have q : (↑r : WithTop ℕ∞) < ↑(r+1 : ℕ) := by exact_mod_cast Nat.lt_succ_self r
  refine (slice_diff j ((h u hu).of_le q.le) ((h v hv).of_le q.le)).trans ?_
  have t (z) (d : z ∈ S ×ˢ ({x} : Set (I → ℝ))) :
      ContDiffAt ℝ (↑(r+1 : ℕ)) F z := by
    obtain ⟨a,c⟩ := z
    obtain ⟨f,e⟩ := d
    change c = x at e
    subst c
    exact h a f
  have e (z) (d : z ∈ S ×ˢ ({x} : Set (I → ℝ))) :
      ‖fderiv ℝ (iteratedFDeriv ℝ r F) z‖ ≤ B := by
    rw [norm_fderiv_iteratedFDeriv]
    obtain ⟨a,c⟩ := z
    obtain ⟨f,e⟩ := d
    change c = x at e
    subst c
    exact b a f
  have l := (s.prod (convex_singleton x)).norm_image_sub_le_of_norm_fderiv_le
    (fun z d => (t z d).differentiableAt_iteratedFDeriv q) e
    (show (v,x) ∈ S ×ˢ ({x} : Set (I → ℝ)) from ⟨hv,rfl⟩)
    (show (u,x) ∈ S ×ˢ ({x} : Set (I → ℝ)) from ⟨hu,rfl⟩)
  simpa only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,sub_self,norm_zero,
    max_eq_left (norm_nonneg _)] using l

end KSVacuum.Hessian.Coordinates
