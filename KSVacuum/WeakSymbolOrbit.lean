import KSVacuum.WeakSymbolFiber
import KSVacuum.WeakGaussianRelabel

/-!
# Finite-order twists give exact periodic tests on the repeated time lattice
-/

noncomputable section
open Finset Matrix Filter Topology Real
open scoped Classical ComplexConjugate
namespace KSVacuum.CircleLog.Probe
open Uneven.Slab

open Weak.Gaussian.Cells
variable {P I J : Type} [Fintype J] [DecidableEq J] {T : ℕ} {α B a : ℝ}
  (h : 0 < T) (O : Rotation J) (z : Space I 1 × J → ℝ)

def seed (i : I) := fun a => z ((i,0),a)

def orbit (T : ℕ) (O : Rotation J) (z : Space I 1 × J → ℝ) (u : Space I T × J) :=
  ((O^(u.1.2.val:ℤ)).val *ᵥ seed z u.1.1) u.2

theorem one_continuation (i : I) (m : ℤ) :
    continuation (by decide : 0 < 1) O z i m = (O^m).val *ᵥ seed z i := by
  rw [continuation,Subsingleton.elim (residue (by decide : 0 < 1) m) 0,
    Nat.cast_one,Int.ediv_one]
  rfl

theorem exact_orbit (q : O^(T:ℤ) = 1) (i : I) (m : ℤ) :
    continuation h 1 (orbit T O z) i m = (O^m).val *ᵥ seed z i := by
  have e : O^((residue h m).val:ℤ) = O^m := by
    rw [residue_cast,Int.emod_def,_root_.zpow_sub,_root_.zpow_mul,q,_root_.one_zpow,inv_one,mul_one]
  rw [continuation,_root_.one_zpow]
  change (1 : Matrix J J ℝ) *ᵥ (fun a => ((O^((residue h m).val:ℤ)).val *ᵥ seed z i) a) = _
  rw [one_mulVec,e]

variable [Fintype I]

theorem orbit_norm (T : ℕ) :
    orbit T O z ⬝ᵥ orbit T O z = T * (z ⬝ᵥ z) := by
  simp only [dotProduct,Fintype.sum_prod_type,Fin.sum_univ_one]
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have w (s : Fin T) : ∑ a, orbit T O z ((i,s),a) * orbit T O z ((i,s),a) =
      seed z i ⬝ᵥ seed z i :=
    orthogonal_dot (O^(s.val:ℤ)) (seed z i) (seed z i)
  simp only [w,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rfl

include h in
theorem orbit_energy (q : O^(T:ℤ) = 1) {t : Terms P I}
    (u : t.Control α B) (p : 0 ≤ α) :
    orbit T O z ⬝ᵥ (spatial T 1 t.H *ᵥ orbit T O z) =
      T * (z ⬝ᵥ (spatial 1 O t.H *ᵥ z)) := by
  rw [all_rows h 1 _ u p,all_rows (by decide) O z u p,← tsum_mul_left]
  refine tsum_congr fun v => ?_
  rw [at_left,at_left,Fin.sum_univ_one]
  have e (s : Fin T) :
      continuation h 1 (orbit T O z) (t.left v).1 s.val ⬝ᵥ
        continuation h 1 (orbit T O z) (t.right v).1 (s.val+t.delay v) =
      seed z (t.left v).1 ⬝ᵥ ((O^t.delay v).val *ᵥ seed z (t.right v).1) := by
    rw [exact_orbit h O z q,exact_orbit h O z q,_root_.zpow_add]
    change _ ⬝ᵥ (((O^(s.val:ℤ)).val * (O^t.delay v).val) *ᵥ _) = _
    rw [← Matrix.mulVec_mulVec,orthogonal_dot]
  simp only [e,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,one_continuation,Fin.val_zero,
    Nat.cast_zero,zero_add,zpow_zero]
  change _ = _ * (_ * ((1 : Matrix J J ℝ) *ᵥ _ ⬝ᵥ _))
  rw [one_mulVec]
  ring

end KSVacuum.CircleLog.Probe
