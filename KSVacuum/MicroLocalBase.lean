import KSVacuum.MicroLocalMomentum
import KSVacuum.MicroLocalRoots
import KSVacuum.MicroLocalAlgebra
import KSVacuum.MicroLocalMark

/-!
# The geometric transport source has a local, uniformly bounded density
-/

noncomputable section
open Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler.Locality

open scoped Quaternion RealInnerProductSpace
open PW.Micro
variable {N M : ℕ} [NeZero N] [NeZero M]
open Finset Haar
variable {x y : Input N M} {r k l q C : ℝ}
variable {f g : Source N M} {a : SpatialSite N M} {D p : ℝ}

theorem tame_momentum (s : Small r) (h : Level k) (u : ratio r ≤ q)
    (e : SpatialEdge N M) (i : Fin 3) :
    Tame r k q e.1 (chargeMomentum r) (momentumC r e i) := by
  have j := s.pos
  have z := axisPrice_pos
  refine ⟨by unfold chargeMomentum; positivity,
    fun _ b => momentumC_smooth s (b.admissible h s) e i,?_,?_⟩
  · intro x b
    have v := (norm_le_pi_norm (motion r x 1) e).trans
      (((motion r x).norm_coe_le_norm _).trans (motion_bound s (b.admissible h s)).le)
    exact bilinear_bound (by linarith only [v,j] : ‖motion r x 1 e‖ ≤ 2*r) (b.axis s h e i)
  intro x y n b d p
  have t : Agree e.1 (0+n) x y := by simpa
  have v := motion_site s (b.admissible h s) (d.admissible h s) u t
    (e := e) (NearSite.refl _ 0) 1
  rw [momentumC,momentumC,p.right e (NearSite.refl _ _)]
  exact bilinear_change v (d.axis s h e i)

def chargeFirst (r k l : ℝ) :=
  3 + ((univ : Finset (Fin 3)).card:ℝ)*chargeMark r k l (chargeMomentum r)

theorem tame_first (s : Small r) (h : Level k) (b : Level l) (t : k < l)
    (v : 0 < q) (u : ratio r ≤ q) (e : SpatialEdge N M) :
    Tame r k q e.1 (chargeFirst r k l) (edgeFirst r e) := by
  have d (i : Fin 3) := (tame_momentum s b u e i).angular s t h v e i
  exact ((Tame.three v).sub (Tame.sum (fun i _ => d i) (d 0).nonneg)).half

end KSVacuum.Physical.MicroEuler.Locality
