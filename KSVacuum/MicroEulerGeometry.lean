import KSVacuum.MicroEulerIncident
import KSVacuum.MicroEulerSmall
import KSVacuum.MicroEulerRadial

/-!
# The spherical constraint for real solutions of the Euler equation
-/

noncomputable section
open Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler

open scoped Quaternion RealInnerProductSpace
open PW.Micro
variable {N M : ℕ} [NeZero N] [NeZero M]

structure Short (r : ℝ) : Prop extends Small r where
  slow : ‖projectQ‖ * r ≤ 1
  radial : 32*r^2 + (‖projectQ‖*r)^2 ≤ 1/8

theorem short_eventually : ∀ᶠ r in 𝓝[>] (0:ℝ), Short r := by
  have a : Continuous (fun r : ℝ => ‖projectQ‖*r) := by fun_prop
  have b : Continuous (fun r : ℝ => 32*r^2+(‖projectQ‖*r)^2) := by fun_prop
  have c : ∀ᶠ r in 𝓝 (0:ℝ), ‖projectQ‖*r < 1 :=
    a.continuousAt.eventually (gt_mem_nhds (by simp))
  have d : ∀ᶠ r in 𝓝 (0:ℝ), 32*r^2+(‖projectQ‖*r)^2 < 1/8 :=
    b.continuousAt.eventually (gt_mem_nhds (by simp))
  filter_upwards [small_eventually,c.filter_mono nhdsWithin_le_nhds,
    d.filter_mono nhdsWithin_le_nhds] with x hx hy hz
  exact ⟨hx,hy.le,hz.le⟩

variable {r : ℝ} {s : Charges N M} {A B : RealField N M} {p w : RealPath N M}
  (h : Solves A B (realForce s) p w) (a : ∀ e, ‖A e‖ = 1)
  (u : Short r) (b : ‖w‖ ≤ ‖projectQ‖ * r)

include h a u b

theorem Solves.field_bound : ‖p‖ ≤ 2 := by
  have e := h.path.recover
  rw [h.first] at e
  have m : ‖A‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => (a i).le
  rw [e]
  rw [position]
  refine (norm_add_le ..).trans ?_
  rw [constant_norm]
  linarith only [m,u.slow,b,primitive_norm w]

theorem Solves.sphere (d : ∀ e, ‖B e‖ = 1) (j : ‖s‖ ≤ r^2)
    (t : I) (e : SpatialEdge N M) : ‖p t e‖ = 1 := by
  let f : RealField N M →L[ℝ] ℍ := ContinuousLinearMap.proj e
  refine sphere_criterion (h.path.map f) (h.equation.map f) ?_ ?_ ?_ t
  · rw [post_apply,h.first]
    exact a e
  · rw [post_apply,h.last]
    exact d e
  intro i
  have m := (p.norm_coe_le_norm i).trans (h.field_bound a u b)
  refine ⟨radial s (p i) (w i) e,
    (radial_bound m j ((w.norm_coe_le_norm i).trans b) e).trans u.radial,?_⟩
  change ⟪realForce s p w i e,p i e⟫ + ⟪w i e,w i e⟫ =
    radial s (p i) (w i) e * (⟪p i e,p i e⟫ - 1)
  rw [realForce_apply,ambient,inner_sub_left,real_inner_smul_left,radial]
  ring

end KSVacuum.Physical.MicroEuler
