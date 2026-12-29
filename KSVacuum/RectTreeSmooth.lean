import KSVacuum.RectTreePath

/-!
# Gauge covariance, support and smoothness of the actual cutoff coordinates
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.TreeChart

open Atlas
variable {k n m l r N M T : ℕ}
  (U : Edge N M T → GroupQ) (x : Vert N M T) (z : Fin 3 → ℤ) (i : Fin 3)

theorem adjoint (g h : GroupQ) :
    reprQ (g * h * g⁻¹) = adj g (reprQ h) := by
  rw [map_mul,map_mul,adj]
  have p : reprQ g ≠ 0 := unit_ne g
  have d : reprQ g⁻¹ = (reprQ g)⁻¹ := by
    apply mul_left_cancel₀ p
    rw [← map_mul,mul_inv_cancel,map_one,mul_inv_cancel₀ p]
  rw [d]
  rfl

theorem chi_frame (H : Vert N M T → GroupQ) :
    embed (chi x z i (changeFrame U H)) = adj (H x)⁻¹ (embed (chi x z i U)) := by
  have h := adjoint (H x)⁻¹ (loop U x z i)
  rw [inv_inv] at h
  simp only [chi,angle_embed,loop_frame]
  exact (congrArg logQ h).trans (logQ_equivariant _ _)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : E}
  {F : E → Edge N M T → GroupQ} (h : ∀ e, FamilyAt u (fun t => F t e))

include h

theorem ordered_family : FamilyAt u (fun t => ordered x z (F t)) :=
  (connector_family _ _ _ h).mul (walk_family _ _ _ h)

theorem loop_family : FamilyAt u (fun t => loop (F t) x z i) :=
  ((ordered_family _ _ h).mul (h _)).mul (ordered_family _ _ h).inv

theorem chi_smooth (d : ℕ) : ContDiffAt ℝ d (fun t => chi x z i (F t)) u := by
  apply contDiffAt_pi.mpr
  intro j
  have p := loop_family x z i h
  unfold FamilyAt at p
  exact (component_smooth j d).contDiffAt.comp u
    (g := component j) (f := fun t => reprQ (loop (F t) x z i)) (p.of_le (by simp))

end KSVacuum.Haar.Forest.Rect.TreeChart
