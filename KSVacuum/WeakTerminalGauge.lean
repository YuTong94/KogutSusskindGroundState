import KSVacuum.WeakTerminalAddresses
import KSVacuum.TreeSection

/-!
# The gauge defined by the spatial trees and the temporal root chain
-/

noncomputable section
open Finset MeasureTheory Real
open scoped Quaternion Classical
namespace KSVacuum.Weak.TerminalChart

open Haar Physical Coordinates
variable {L n : ℕ} (hl : 0 < L) (hn : 0 < n)

abbrev Data (L n : ℕ) := Branches L n → GroupQ

def rootGauge (b : Data L n) (j : Fin n) :=
  transport (fun i => b (.inr i)) j.val

def gauges (hl : 0 < L) (b : Data L n) (v : Vertex L n) :=
  rootGauge b v.1 * Haar.frame hl (fun i => b (.inl (v.1,i))) v.2

private theorem gauges_gen {G : Type} [Group G] [MeasurableSpace G] [MeasurableMul₂ G]
    (v : Vertex L n) : Measurable (fun b : Branches L n → G =>
      transport (fun i => b (.inr i)) v.1.val *
        Haar.frame hl (fun i => b (.inl (v.1,i))) v.2) := by
  have a : Measurable (fun b : Branches L n → G => fun i : Fin (n-1) => b (.inr i)) :=
    Measurable.of_eval fun i => measurable_pi_apply (.inr i : Branches L n)
  have c : Measurable (fun b : Branches L n → G => fun i : Haar.Branch L => b (.inl (v.1,i))) :=
    Measurable.of_eval fun i => measurable_pi_apply (.inl (v.1,i) : Branches L n)
  exact ((Haar.transport_measurable (G := G) (n-1) v.1.val).comp a).mul
    ((Haar.frame_measurable (G := G) hl v.2).comp c)

theorem gauges_meas (v : Vertex L n) : Measurable (fun b : Data L n => gauges hl b v) :=
  gauges_gen hl (G := GroupQ) v

theorem gauges_at_root (b : Data L n) (j : Fin n) : gauges hl b (j,origin hl) = rootGauge b j := by
  simp [gauges,origin,Haar.frame,transport]

theorem rotate_up (j : Fin n) (u : j.val < n-1) : (finRotate n j).val = j.val+1 := by
  cases n with
  | zero => exact Fin.elim0 j
  | succ n =>
    obtain ⟨i,a⟩ := j
    rw [finRotate_of_lt (show i < n by simp at u; omega)]

theorem chain_step (b : Data L n) (j : Fin (n-1)) :
    rootGauge b ⟨j.val,j.isLt.trans_le (Nat.sub_le _ _)⟩ * b (.inr j) =
      rootGauge b (finRotate n ⟨j.val,j.isLt.trans_le (Nat.sub_le _ _)⟩) := by
  rw [rootGauge,rootGauge,rotate_up _ j.isLt,transport,dite_eq_left j.isLt]

theorem spatial_tree (V : Config L) (e : Haar.Branch L) :
    Haar.frame hl (fun i => V i.val) e.val.1 * V e.val *
      (Haar.frame hl (fun i => V i.val) (Haar.target hl e.val))⁻¹ = 1 := by
  change transform hl (Physical.Slice.based hl V) V e.val = 1
  apply Subtype.ext
  change reprQ (transform hl _ V e.val) = reprQ 1
  rw [← field_at hl,transform_field,Physical.Slice.based_eq,map_one]
  exact Physical.Slice.tree_slots hl V e.val e.property

def trees (hl : 0 < L) (U : Terminal L n) : Data L n := U ∘ branchBond hl

theorem tree_link (U : Terminal L n) (i : Branches L n) :
    act hl U (gauges hl (trees hl U))⁻¹ (branchBond hl i) = 1 := by
  simp only [act,Pi.inv_apply,inv_inv]
  rcases i with ⟨j,e⟩|j
  · let V : Config L := fun e => U (j,e.1,some e.2)
    let g := Haar.frame hl (fun i => V i.val)
    let t := rootGauge (trees hl U) j
    change t*g e.val.1 * V e.val * (t*g (Haar.target hl e.val))⁻¹ = 1
    rw [mul_inv_rev,← mul_assoc,mul_assoc t,mul_assoc t,spatial_tree hl V e,mul_one,mul_inv_cancel]
  simp only [branchBond,src,dst,gauges_at_root]
  exact mul_inv_eq_one.mpr (chain_step (trees hl U) j)

end KSVacuum.Weak.TerminalChart
