import KSVacuum.EllipticCoverEnergyBoundary
import KSVacuum.EllipticUnitRead

/-!
# Identity on the unblocked cover and convergence of its actual force
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open MeasureTheory Filter LinearMap
open scoped InnerProductSpace ComplexConjugate Topology
variable {n b d k N m L : ℕ} {i j : ℤ}
namespace Exhaustion

open scoped ENNReal
namespace Energy

variable {T M l : ℕ} {c B : ℝ} {g f : AxisMap k}
open Fin.CommRing
variable {α : ℝ} (hc : 0 < c) (e : scale c ≤ B) (a : Fin 3)

theorem read_id (U : Coeff) : read identityAxis identityAxis U = U := by
  funext ⟨t,i,x,y⟩
  simp [read,spatial,readC,readR,identity_sample,planeAt]

theorem entry_id (i : Fin 3) (p z : Point) :
    entry identityAxis identityAxis i p z = if z = p then 1 else 0 := by
  simp [entry,spatial,readC,readR,identity_sample,delta,apply_ite]
  split <;> rfl

theorem pull_id (V : Coeff) : pull identityAxis identityAxis V = V := by
  funext ⟨t,i,x,y⟩
  simp [pull,twin,entry_id,ite_mul]

theorem unit_sum : Summable (unitAt a) :=
  (hasSum_ite_eq (0,a,0,0) (1:ℂ)).summable

theorem unit_density (α : ℝ) : HasSum (density 1 α (unitAt a)) 1 := by
  refine (hasSum_ite_eq (0,a,0,0) (1:ℝ)).congr_fun fun z => ?_
  by_cases h : z = (0,a,0,0)
  · simp [density,h,unitAt,length,radius]
  simp [density,unitAt,h]

def singleGrid (d : ℕ) :=
  potential (data (identity_regular (width d)) (identity_regular (width d)) hc e a (width d))

theorem single_limit : Tendsto (singleGrid hc e a) atTop (𝓝 (unitAt a)) := by
  refine (pulse_limit a).congr fun d => ?_
  exact (periodic (identity_regular (width d)) (identity_regular (width d)) hc e a
    (width d)).symm.trans (read_id _)

include hc e in
theorem single_bound (u : Rate B α) (l : α ≤ jointExponent B) (v : Index) :
    ‖elastic 1 c (unitAt a) v‖ ≤ boundaryCost B * exp (-α * length 1 v) := by
  have b (d : ℕ) (z : Index) : ‖singleGrid hc e a d z‖ ≤ jointBound B :=
    (norm_fst_le _).trans (uniform (identity_regular (width d)) (identity_regular (width d))
      hc e a (width d) z)
  apply le_of_tendsto (elastic_limit b (tendsto_pi_nhds.mp (single_limit hc e a)) hc 1 v).norm
  obtain ⟨t,i,x,y⟩ := v
  filter_upwards [wide t,wide x,wide y] with d ht hx hy
  have r := column_force (identity_regular (width d)) (identity_regular (width d)) hc e
    (origin (width d) a) u l (identity_mass _) (identity_mass _) (-(t:Fin (width d))) (x,y) i
  simp only [separation,identity_anchor,origin,plane_distance hx hy,clock_distance ht,
    Nat.cast_one,one_mul] at r
  rw [singleGrid,finite_equation,neg_mul]
  exact r

end Energy

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
