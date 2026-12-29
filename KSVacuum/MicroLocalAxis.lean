import KSVacuum.MicroLocalDomain

/-!
# A uniform radius for perturbations along terminal angular vector fields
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

def axisPrice : ℝ := (∑ i : Fin 3, ‖includeQ (Atlas.gen i)‖)*outer + 1

theorem axisPrice_pos : 0 < axisPrice := by
  have := outer_pos
  unfold axisPrice
  positivity

theorem Box.terminal (b : Box r k x) (s : Small r) (h : Level k) :
    ‖x.2.1‖ ≤ outer := by
  obtain ⟨u,w,_⟩ := b.admissible h s
  have v := norm_add_le (x.2.1-x.1) x.1
  rw [sub_add_cancel] at v
  linarith only [u,w,v,s.unit]

theorem Box.axis (b : Box r k x) (s : Small r) (h : Level k)
    (e : SpatialEdge N M) (i : Fin 3) : ‖axisC i (x.2.1 e)‖ ≤ axisPrice := by
  have t : ‖includeQ (Atlas.gen i)‖ ≤ ∑ j : Fin 3, ‖includeQ (Atlas.gen j)‖ :=
    single_le_sum (f := fun j => ‖includeQ (Atlas.gen j)‖)
      (fun _ _ => norm_nonneg _) (mem_univ i)
  exact (norm_mul_le ..).trans ((mul_le_mul t ((norm_le_pi_norm _ _).trans
    (b.terminal s h)) (norm_nonneg _) ((norm_nonneg _).trans t)).trans
      (le_add_of_nonneg_right zero_le_one))

theorem Box.basis (b : Box r k x) (s : Small r) (h : Level k)
    (e : SpatialEdge N M) (i : Fin 3) : ‖basisC e i x‖ ≤ axisPrice := by
  have t := axisPrice_pos.le
  rw [basisC,Prod.norm_def,Prod.norm_def,norm_zero,norm_zero]
  refine max_le t (max_le ((pi_norm_le_iff_of_nonneg t).mpr ?_) t)
  intro j
  change ‖if j = e then axisC i (x.2.1 e) else 0‖ ≤ axisPrice
  split
  · exact b.axis s h e i
  rwa [norm_zero]

end KSVacuum.Physical.MicroEuler.Locality
