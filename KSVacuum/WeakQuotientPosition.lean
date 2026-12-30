import KSVacuum.WeakQuotientAligned
import KSVacuum.WeakQuotientGradient

/-!
# The physical time slot of each internal potential coordinate
-/

noncomputable section
open Finset Real MeasureTheory Filter Topology
open scoped Classical
namespace KSVacuum.QuotientVolume.Torus

open Haar Haar.Forest Physical.PW.Micro KSVacuum.QuotientVolume.Interval
open Fin.CommRing
variable {N M S d : ℕ} [NeZero N] [NeZero M] [NeZero S] [NeZero d]
    {P : Rect.Mesh d N N (S*d) M M S}

open KSVacuum.QuotientVolume.Circle

def blockTime (S d : ℕ) [NeZero S] [NeZero d] : Fin S × Fin d ≃ ZMod (S*d) :=
  finProdFinEquiv.trans (ZMod.finEquiv (S*d)).toEquiv

def origin (N S d : ℕ) [NeZero N] [NeZero S] [NeZero d] :
    (Fin S × Fin d) × Sites N ≃ Rect.Vert N N (S*d) where
  toFun x := (((spatialSiteEquiv N).symm x.2).1,
    ((spatialSiteEquiv N).symm x.2).2,blockTime S d x.1)
  invFun x := ((blockTime S d).symm x.2.2,spatialSiteEquiv N (x.1,x.2.1))
  left_inv x := by simp
  right_inv x := by simp

theorem position_time (t : Fin S × Fin d) (v : Sites N) :
    (origin N S d (t,v)).2.2 = ZMod.finEquiv (S*d) (finProdFinEquiv t) := rfl

theorem turn_value (i : Fin d) : (finRotate d i).val =
    if i.val+1=d then 0 else i.val+1 := by
  cases d with
  | zero => exact i.elim0
  | succ n =>
    rw [coe_finRotate]
    simp only [Fin.ext_iff,Fin.val_last,Nat.succ.injEq]

/-- The stored root coordinates are ending partial sums. Thus rotating
only their time labels aligns them with the actual vertex values. -/
def turn (N d : ℕ) [NeZero N] : GaugeIndex N d ≃ GaugeIndex N d where
  toFun x := (if x.2.1 = root (NeZero.pos N) then finRotate d x.1 else x.1,x.2)
  invFun x := (if x.2.1 = root (NeZero.pos N) then (finRotate d).symm x.1 else x.1,x.2)
  left_inv x := by
    by_cases h : x.2.1 = root (NeZero.pos N) <;>
      simp only [h,↓reduceIte,Equiv.symm_apply_apply,Prod.mk.eta]
  right_inv x := by
    by_cases h : x.2.1 = root (NeZero.pos N) <;>
      simp only [h,↓reduceIte,Equiv.apply_symm_apply,Prod.mk.eta]

def coordinate (N S d : ℕ) [NeZero N] [NeZero S] [NeZero d] :
    Fin S × GaugeIndex N d ≃ Rect.Vert N N (S*d) × Fin 3 :=
  (Equiv.prodCongr (Equiv.refl _) (turn N d)).trans
    ((Equiv.prodAssoc _ _ _).symm.trans
      ((Equiv.prodAssoc _ _ _).symm.trans
        (Equiv.prodCongr (origin N S d) (Equiv.refl _))))

theorem coordinate_apply (j : Fin S) (i : Fin d) (v : Sites N) (c : Fin 3) :
    coordinate N S d (j,i,v,c) =
      (origin N S d ((j,if v = root (NeZero.pos N) then finRotate d i else i),v),c) := rfl

end KSVacuum.QuotientVolume.Torus
