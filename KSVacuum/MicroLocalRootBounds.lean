import KSVacuum.MicroLocalObserved
import KSVacuum.MicroLocalPeriod
import KSVacuum.MicroLocalCost
import KSVacuum.MicroCovariancePhysical
import KSVacuum.CoverKernelMicroBounds

/-!
# Simultaneous physical root bounds for the classical action and four transport terms
-/

noncomputable section
open Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice

open scoped Quaternion RealInnerProductSpace
open Physical Physical.PW.Micro Physical.MicroEuler
open Perturbed.Variance.Roots Atlas
variable {N M T : ℕ} [NeZero N] [NeZero M] [NeZero T]
  {r S δ c : ℝ} {U V : Edge N M T → GroupQ}
open Locality Finset
variable {i : ℕ} {k p C : ℝ}

theorem physical_roots (w : Slab r S c) (d : c ≤ r/2) (v : Level p)
    (u : ratio r ≤ p) (h : 1/2 < k) (z : AllOrders r k p 3) :
    ∃ R μ E ν D K, RootBounds r c R S μ E ν D K := by
  obtain ⟨C,t⟩ := z
  have hc := (t 0 (by decide)).one.pos
  have hp := v.pos
  have hs := w.radius
  obtain ⟨μ,E,a,b,g⟩ := energy_exterior w d le_rfl v u
  obtain ⟨H,f⟩ := energy_cost w d le_rfl
  obtain ⟨L,l⟩ := point_cost c
  have size : 0 ≤ max E (4*C*(p^2)⁻¹) := b.trans (le_max_left ..)
  have price : 0 ≤ 2*C*p⁻¹ := by positivity
  refine ⟨min 1 (S/12),min μ (-Real.log p/2),max E (4*C*(p^2)⁻¹),-Real.log p/4,
    2*C*p⁻¹,groupedPrice H (sourceCost r k C L),by positivity,hs,lt_min a (short_rate v),
    size,by linarith only [short_rate v],price,?_,?_,?_,?_,?_⟩
  · intro N M T _ _ _ j hj x X hx
    obtain ⟨i,q⟩ := root_radius hx
    cases j with
    | zero => exact f x X i q
    | succ j => exact site_cost h w d le_rfl (t j (by omega)).one (x := x) (l x.2.2 X i) q
  · intro N M T _ _ _ j hj
    cases j with
    | zero => exact exterior_rate g le_rfl (min_le_left ..) (le_max_left ..) size
    | succ j =>
      exact exterior_rate (transported_exterior w d le_rfl v h (t j (by omega)).one)
        le_rfl (min_le_right ..) (le_max_right ..) size
  · intro N M T _ _ _ j _
    exact rootOrder_gauge w le_rfl j
  · intro N M T _ _ _ j _
    exact rootOrder_shift w le_rfl j
  · intro n m l N M T _ _ _ _ _ _ j hj b L u U q a
    cases j with
    | zero =>
      rw [rootOrder,rootOrder,energy_repeat w d le_rfl b U q a,sub_self,abs_zero]
      exact mul_nonneg price (Real.exp_pos _).le
    | succ j =>
      exact transported_compare w d le_rfl v h (t j (by omega)) b L u U q a

end KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
