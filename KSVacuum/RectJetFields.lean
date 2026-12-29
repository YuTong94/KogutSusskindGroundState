import KSVacuum.RectJetRestore

/-!
# Uniform pointwise estimates for all links produced by the nonlinear reconstruction
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.Jets

open Atlas
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : E}
    {k n m l r N M T : ℕ} {C D K : ℝ}
    {U : E → Edge N M T → GroupQ} (h : ∀ e, AtLink r u (fun t => U t e) D)
    (x : Vert N M T) (i : Fin 3)
    (P : Mesh k N M T n m l) (v : Vert n m l) (p : Port)
variable [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]
open StarBlock Atlas.ArrayChart
variable {B : E → Edge n m l → GroupQ} (hb : ∀ e, AtLink r u (fun t => B t e) D)
    {y : E → P.Residual → Color} (hy : ∀ e, AtLink r u (fun t => rotate (y t e)) D)
    (s : P.Star) (j : Fin 6) (q : Sample k) (w : Mesh.Window k)
variable (a : Bounds w r C) (hu : (B u,y u) ∈ P.domain w)

include hb hy a hu in
theorem fields_rate (e : Edge N M T) :
    AtLink r u (fun t => P.fields w (B t) (y t) e) (outputRate k r C D) := by
  by_cases b : P.routing.used e
  · simp only [P.fields_tree w e b]
    exact .const _ (output_nonneg _ _ _ (hb (0,0)).scale)
  by_cases l : P.reserved e
  · obtain ⟨g,rfl⟩ := (P.child_range e).mpr l
    have v := (solved_rate P hb hy w a hu g).mono
      (le_max_left (reservedRate k r C D) (freeRate k D))
    by_cases j : g.2.2 = true
    · simp only [Mesh.fields_pivot,j,ite_true]
      exact v.inv
    simp only [Mesh.fields_pivot,ite_eq_right j]
    exact v
  let f : P.Residual := ⟨⟨e,b⟩,mt (P.starLink_iff _).mp l⟩
  change AtLink r u (fun t => P.fields w (B t) (y t) f.val.val) _
  simp only [Mesh.fields_free]
  exact (put_rate P hb hy f).mono (le_max_right _ _)

include a in
theorem rotation_rate {z : E → Color} (h : At r u z 1 1) :
    AtLink r u (fun t => rotate (z t)) (prefactor r C) := by
  have q := h.bound 0 (Nat.zero_le _)
  rw [norm_iteratedFDeriv_zero,pow_zero,one_mul] at q
  have t := a.exp.compose h (by rwa [Metric.mem_closedBall,dist_zero_right])
  rw [← mul_one (prefactor r C)]
  exact t.unit (repr_unit _).le

end KSVacuum.Haar.Forest.Rect.Jets
