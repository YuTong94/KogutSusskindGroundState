import KSVacuum.EllipticCoverEnergyUniqueness

/-!
# Summation along fibers as a contraction from absolute sums to square sums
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

variable {G H : Type} [DecidableEq H] (P : G → H)

theorem absolute (u : Signal G 1) : Summable (fun i => ‖u i‖) := by
  simpa using (u.memℓp.summable (expo 1))

theorem absolute_norm (u : Signal G 1) : (∑' i, ‖u i‖) = ‖u‖ := by
  simpa using (lp.norm_eq_tsum_rpow (expo 1) u).symm

def deposit (u : Signal G 1) (z : G) : Signal H 2 := lp.single 2 (P z) (u z)

theorem deposit_norm (u : Signal G 1) (z : G) : ‖deposit P u z‖ = ‖u z‖ :=
  lp.norm_single (E := fun _ : H => ℂ) (p := 2) (by norm_num) (P z) (u z)

theorem deposit_absolute (u : Signal G 1) : Summable (fun z => ‖deposit P u z‖) := by
  simp only [deposit_norm]
  exact absolute u

theorem deposit_sum (u : Signal G 1) : Summable (deposit P u) :=
  (deposit_absolute P u).of_norm

def collect : Signal G 1 →ₗ[ℂ] Signal H 2 where
  toFun u := ∑' z, deposit P u z
  map_add' u v := by
    rw [← (deposit_sum P u).tsum_add (deposit_sum P v)]
    exact tsum_congr fun z => lp.single_add (E := fun _ : H => ℂ) 2 (P z) (u z) (v z)
  map_smul' a u := by
    change _ = a • ∑' z, deposit P u z
    rw [← (deposit_sum P u).tsum_const_smul]
    exact tsum_congr fun z => lp.single_smul (E := fun _ : H => ℂ) 2 (P z) a (u z)

def fold : Signal G 1 →L[ℂ] Signal H 2 :=
  (collect P).mkContinuous 1 (by
    intro u
    rw [one_mul]
    refine (norm_tsum_le_tsum_norm (deposit_absolute P u)).trans ?_
    simp only [deposit_norm,absolute_norm,le_refl])

theorem fold_sum (u : Signal G 1) : HasSum (deposit P u) (fold P u) := (deposit_sum P u).hasSum

theorem fold_at (u : Signal G 1) (x : H) :
    HasSum (fun z => if P z = x then u z else 0) (fold P u x) := by
  refine ((lp.evalCLM ℂ (fun _ => ℂ) 2 x).hasSum (fold_sum P u)).congr_fun fun z => ?_
  change _ = deposit P u z x
  simp [deposit,lp.single_apply,Pi.single_apply,eq_comm]

theorem fold_work (u : Signal G 1) (v : Signal H 2) :
    HasSum (fun z => conj (v (P z)) * u z) ⟪v,fold P u⟫_ℂ := by
  refine ((innerSL ℂ v).hasSum (fold_sum P u)).congr_fun fun z => ?_
  change _ = ⟪v,deposit P u z⟫_ℂ
  rw [lp.inner_eq_tsum,tsum_eq_single (P z)]
  · rw [deposit,lp.single_apply_self,RCLike.inner_apply,mul_comm]
  intro y hy
  rw [deposit,lp.single_apply_ne _ _ _ hy,inner_zero_right]

end Energy

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
