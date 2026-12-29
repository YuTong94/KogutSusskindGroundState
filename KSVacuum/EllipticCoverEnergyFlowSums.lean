import KSVacuum.EllipticCoverEnergyFlowGeometry
import KSVacuum.EllipticPeriodicRows

/-!
# Exponential sums about any coarse root on the infinite lattice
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

namespace Flow

open PeriodicGrid Fin.CommRing
variable {r : ℕ} {g f g' f' : AxisMap k} {j : Index}
  {B c α R t : ℝ} {a : Fin 3} {x y τ u v : ℤ}
  {X Y : VectorField Energy.Lattice 2}

def reflect (v : Energy.Lattice) : Index ≃ Index where
  toFun z := (v.1-z.1,z.2.1,v.2.1-z.2.2.1,v.2.2-z.2.2.2)
  invFun z := (v.1-z.1,z.2.1,v.2.1-z.2.2.1,v.2.2-z.2.2.2)
  left_inv z := by simp
  right_inv z := by simp

def shell (γ : ℝ) := ∑' z : Index, exp (-γ * rootDist 0 z)

theorem exp_sum (h : 0 < α) (v : Energy.Lattice) :
    HasSum (fun z => exp (-α * rootDist v z)) (shell α) := by
  have a : Summable (fun z : Index => exp (-α * rootDist 0 z)) := by
    refine (space_time_sum h h).congr fun z => ?_
    simp only [rootDist,Prod.fst_zero,Prod.snd_zero,zero_sub,radius,Int.natAbs_neg,
      mul_add,neg_mul,neg_add]
  have e := (reflect v).hasSum_iff.mpr a.hasSum
  refine e.congr_fun fun z => ?_
  simp [rootDist,reflect,radius]

theorem shell_nonneg (α : ℝ) : 0 ≤ shell α := tsum_nonneg fun _ => (exp_pos _).le

def Row (v : Energy.Lattice) (γ C : ℝ) (F : Index → ℂ) :=
  Summable (fun z => exp (γ*rootDist v z)*‖F z‖) ∧
    (∑' z, exp (γ*rootDist v z)*‖F z‖) ≤ C

theorem decay_row (w : Rate B α) (g f : AxisMap k) (v : Energy.Lattice)
    {C : ℝ} (h : 0 ≤ C) {F : Index → ℂ}
    (d : ∀ z, ‖F z‖ ≤ C * exp (-(α/2/2)*distance k (v - shiftByRoot g f z))) :
    Row (cellAt g f v) (α/2/2/2) (C * exp 1 * shell (α/2/2/2)) F := by
  have b := quarter_rate w
  let γ := α/2/2/2
  let X := cellAt g f v
  have s := (exp_sum (half_pos b.pos) X).mul_left (C * exp 1)
  have p (z : Index) : exp (γ*rootDist X z)*‖F z‖ ≤ C * exp 1 * exp (-γ*rootDist X z) := by
    refine (mul_le_mul_of_nonneg_left (d z) (exp_pos _).le).trans ?_
    rw [mul_left_comm,mul_assoc C,← exp_add,← exp_add]
    apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr _) h
    have l := mul_le_mul_of_nonneg_left (cell_dist g f v z) b.pos.le
    unfold X γ
    linarith [w.bound.2]
  have m := Summable.of_nonneg_of_le (fun z => mul_nonneg (exp_pos _).le (norm_nonneg _)) p s.summable
  exact ⟨m,(m.tsum_le_tsum p s.summable).trans_eq s.tsum_eq⟩

end Flow

end Energy

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
