import KSVacuum.WeakSymbolPeriodic
import KSVacuum.RectTreeGap
import KSVacuum.EllipticCoverEnergyFlowCovariant

/-!
# Regrouping periodic response energies into paired-clock cells
-/

noncomputable section
open Finset Matrix Filter Topology Real
open scoped Classical ComplexConjugate Quaternion
namespace KSVacuum.CircleLog.Probe
open Uneven.Slab Uneven.Slab.Elliptic Exhaustion Energy.Flow
open Haar.Forest.Rect Haar.Forest.Rect.TreeChart
open Weak.Gaussian.Cells

variable {N M l q : ℕ} [NeZero N] [NeZero M] [NeZero l] [NeZero q] [NeZero (q*l)]

def clock (q l : ℕ) [NeZero l] [NeZero (q*l)] : Fin q × ZMod l ≃ ZMod (q*l) :=
  (Equiv.prodCongr (Equiv.refl (Fin q)) (ZMod.finEquiv l).symm.toEquiv).trans
    (finProdFinEquiv.trans (ZMod.finEquiv (q*l)).toEquiv)

omit [NeZero q] in
theorem clock_val (s : Fin q) (t : ZMod l) : (clock q l (s,t)).val = t.val + s.val*l := by
  have f (n : ℕ) [NeZero n] (i : Fin n) : (ZMod.finEquiv n i).val = i.val := by
    cases n with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ n => rfl
  have g : ((ZMod.finEquiv l).symm t).val = t.val := by
    rw [← f l, RingEquiv.apply_symm_apply]
  change (ZMod.finEquiv (q*l) (finProdFinEquiv (s,(ZMod.finEquiv l).symm t))).val = _
  rw [f,finProdFinEquiv_apply_val,g]
  ring

def chunks (q l : ℕ) [NeZero l] [NeZero (q*l)] :
    Fin q × Vert N M l ≃ Vert N M (q*l) where
  toFun z := (z.2.1,z.2.2.1,clock q l (z.1,z.2.2.2))
  invFun v := (((clock q l).symm v.2.2).1,v.1,v.2.1,((clock q l).symm v.2.2).2)
  left_inv z := by simp
  right_inv z := by simp

omit [NeZero N] [NeZero M] [NeZero q] in
theorem chunks_root (s : Fin q) (v : Vert N M l) :
    root (chunks q l (s,v)) = root v + Energy.stride l N M (s.val,0,0) := by
  simp [chunks,root,clock_val,Energy.stride]

variable {k X Y : ℕ} {g f : Uneven.AxisMap k} {c B β : ℝ} (D : Responses g f c)

omit [NeZero q] in
theorem energy_chunks (p : g.Repeats N X) (r : f.Repeats M Y)
    (u : CompleteGrid g f c B β) (hc : 0 < c) (A : Haar.Forest.Rect.Edge N M (q*l) → ℍ) :
    leading D A = ∑ s : Fin q, ∑ v : Vert N M l, ∑ a,
      D.value (root v) (lifted A a ∘ Energy.offset ((s.val:ℤ)*l,0,0)) := by
  rw [leading,sum_comm,← (chunks q l).sum_comp,Fintype.sum_prod_type]
  refine sum_congr rfl fun s _ => sum_congr rfl fun v _ => sum_congr rfl fun a _ => ?_
  rw [chunks_root,D.shift_value p r l _ u hc]
  simp [Energy.stride]

end KSVacuum.CircleLog.Probe
