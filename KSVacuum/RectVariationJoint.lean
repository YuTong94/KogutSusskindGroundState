import KSVacuum.RectVariationParents

/-!
# All joint derivatives of the actual reconstructed links in a parent chart
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas TreeChart TreeChart.Series Hessian Hessian.Coordinates Jets Metric Finset
variable {k n m l r N M T : ℕ}
  {V W : Edge n m l → GroupQ} {X Y : Edge n m l → Color}
  (w : Window k) {ε δ : ℝ}
variable (P : Mesh k N M T n m l) (x : Vert N M T)
  [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]
  {d : ℕ} {α C J R : ℝ} {A : Coefficient d}
  (q : Bounds w r C)
  {u : P.Scalar → ℝ} (b : Curvature V (w.parent/2)) (h : ‖u‖ ≤ w.core)
  (g : ‖X‖ ≤ w.parentRadius)
  (s : Controlled A α J) (p : 0 < α) (c : 0 ≤ J)

abbrev Joint := (Edge n m l → Color) × (P.Scalar → ℝ)

include h q in
theorem joint_free (e : P.Residual) :
    AtLink r ((X,u) : P.Joint) (fun t => rotate (P.bundle t.2 e)) (prefactor r C) := by
  let f : P.Joint →L[ℝ] Color :=
    (ContinuousLinearMap.proj e).comp (P.bundle.comp (ContinuousLinearMap.snd ℝ _ _))
  have t : ‖f‖ ≤ 1 := f.opNorm_le_bound zero_le_one fun z => by
    rw [one_mul]
    exact (norm_le_pi_norm (P.bundle z.2) e).trans
      ((P.bundle_norm z.2).trans_le (norm_snd_le z))
  exact rotation_rate w q (at_linear f t ((P.component_core w h e).trans (min_le_left _ _)))

include g q in
theorem joint_parent (e : Edge n m l) :
    AtLink r ((X,u) : P.Joint) (fun t => shiftedParent V t.1 e) (prefactor r C) := by
  let f : P.Joint →L[ℝ] Color :=
    (ContinuousLinearMap.proj e).comp (ContinuousLinearMap.fst ℝ _ _)
  have t : ‖f‖ ≤ 1 := f.opNorm_le_bound zero_le_one fun z => by
    rw [one_mul]
    exact (norm_le_pi_norm z.1 e).trans (norm_fst_le z)
  have a : ‖f (X,u)‖ ≤ 1 := (norm_le_pi_norm X e).trans (g.trans (min_le_left _ _))
  have f₁ := rotation_rate w q (at_linear f t a)
  exact (f₁.mul (AtLink.const (V e) le_rfl)).mono (by rw [add_zero])

include q b h g

theorem joint_fields (e : Edge N M T) :
    AtLink r ((X,u) : P.Joint)
      (fun t => P.fields w (shiftedParent V t.1) (P.bundle t.2) e) (rate k r C) :=
  fields_rate P (B := fun t : P.Joint => shiftedParent V t.1) (y := fun t => P.bundle t.2)
    (P.joint_parent w q g) (P.joint_free w q h) w q ⟨shifted_ok w b g,P.in_cube w h⟩ e

def jointRoot (w : Window k) (A : Coefficient d) (V : Edge n m l → GroupQ)
    (x : Vert N M T) (t : P.Joint) :=
  P.rootAction w A (shiftedParent V t.1) x t.2

include s p c

theorem joint_smooth : ContDiffAt ℝ r (P.jointRoot w A V x) (X,u) :=
  (pulled_root (root x) p s (P.joint_fields w q b h g) c).smooth

theorem joint_bound : ‖iteratedFDeriv ℝ r (P.jointRoot w A V x) (X,u)‖ ≤
    unitCost r d α (rate k r C) * J :=
  pulled_cost (root x) p s (P.joint_fields w q b h g) c

end KSVacuum.Haar.Forest.Rect.Mesh
