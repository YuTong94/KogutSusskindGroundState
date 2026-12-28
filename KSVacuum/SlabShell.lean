import KSVacuum.SlabEffective
import KSVacuum.HessianShell

/-!
# Summable exponential weights on the full set of output links
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab

open scoped InnerProductSpace ComplexConjugate
open LinearMap
variable {k m N : ℕ} [NeZero m] [NeZero N] {g f : AxisMap k}
variable {D : ℂ} {B c t ε δ : ℝ} (h : g.Regular m N) (p' : f.Regular m N)
  (a : Parameters D c t B)
variable {T : ℕ} {i j : Link m}
open Hessian
variable [NeZero T] {γ : ℝ}

theorem time_metric (d : Fin T) :
    (Grid.cycle T).dist 0 (ZMod.finEquiv T d) = timeDistance d := by
  have v : (ZMod.finEquiv T d).val = d.val := by
    cases T with
    | zero => exact False.elim ((NeZero.ne 0) rfl)
    | succ n => rfl
  change (0 - ZMod.finEquiv T d).valMinAbs.natAbs = min d.val (T-d.val)
  rw [zero_sub,ZMod.natAbs_valMinAbs_neg,ZMod.valMinAbs_def_pos,v]
  split <;> omega

theorem time_shell (p : 0 < γ) :
    ∑ d : Fin T, exp (-(γ/2) * (timeDistance d:ℝ)) ≤ price 2 γ 1 := by
  have r := (Grid.cycle_volume T).growth.shell (by norm_num) p 0
  rw [← (ZMod.finEquiv T).toEquiv.sum_comp (fun x => exp (-(γ/2)*(Grid.cycle T).d 0 x))] at r
  simpa only [Grid.d,RingEquiv.toEquiv_eq_coe,RingEquiv.coe_toEquiv,time_metric] using r

theorem plane_growth (m : ℕ) [NeZero m] : (PlaneGrid m).Growth 4 2 := by
  convert ((Grid.cycle_volume m).box (Grid.cycle_volume m) (by norm_num)).growth using 1
  norm_num

def shellPrice (γ : ℝ) := 3*price 4 γ 2 * price 2 γ 1

theorem link_shell (p : 0 < γ) (x : ZMod m × ZMod m) :
    ∑ i : Link m, exp (-(γ/2) * (PlaneGrid m).d i.2 x) ≤ 3*price 4 γ 2 := by
  rw [Fintype.sum_prod_type]
  simp only [Grid.flip (PlaneGrid m) _ x, sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_left ((plane_growth _).shell (by norm_num) p x) (by norm_num)

theorem travel_shell (p : 0 < γ) (x : ZMod m × ZMod m) :
    ∑ d : Fin T, ∑ i : Link m, exp (-(γ/2) * travel i x d) ≤ shellPrice γ := by
  unfold shellPrice
  apply le_trans _ (mul_le_mul (link_shell p x) (time_shell (T := T) p)
    (sum_nonneg fun _ _ => (exp_pos _).le)
    (mul_nonneg (by norm_num) (price_nonneg (by norm_num) p _)))
  simp_rw [travel,mul_add,exp_add]
  rw [mul_sum]
  exact le_of_eq (sum_congr rfl fun d _ => (sum_mul _ _ _).symm)

theorem sum_decay (p : 0 < γ) (x : ZMod m × ZMod m) (C : ℝ) (hp : 0 ≤ C)
    (w : Fin T → Link m → ℝ)
    (u : ∀ d i, w d i ≤ C * exp (-(γ * travel i x d))) :
    ∑ d, ∑ i, exp (γ/2 * travel i x d) * w d i ≤ C * shellPrice γ := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (travel_shell (T := T) p x) hp)
  simp only [mul_sum]
  refine sum_le_sum fun d _ => sum_le_sum fun i _ => ?_
  apply (mul_le_mul_of_nonneg_left (u d i) (exp_pos _).le).trans_eq
  rw [mul_left_comm,← exp_add]
  ring_nf

end KSVacuum.Uneven.Slab
