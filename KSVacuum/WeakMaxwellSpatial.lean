import KSVacuum.WeakMaxwellContinuous
import KSVacuum.RectTreeHood

/-!
# Spatial periodicity with fixed absolute time even at the twisted seam
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.TreeChart.Twisted

open Weak Weak.TerminalChart Oscillator.Colour
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow
variable {L n : ℕ} [NeZero n] (hl : 0 < L) (Ω : GroupQ) (z : Coordinates.Space hl (Fin n))
variable {k X Y : ℕ} {g f : Uneven.AxisMap k} {c γ J K B β : ℝ} {D : Responses g f c}

variable [NeZero L]

theorem data_period (a : Fin 3) (d : Energy.Lattice) (t : (Energy.stride n L L d).1 = 0) :
    data hl Ω z a ∘ Energy.offset (Energy.stride n L L d) = data hl Ω z a := by
  have e (v : Site) : Coordinates.index hl (v+(Energy.stride n L L d).2) =
      Coordinates.index hl v := by
    simp [Coordinates.index,← Slices.coord_cast,Energy.stride]
  funext i
  simp only [Function.comp_apply,data,letter,Energy.offset,t,add_zero,Coordinates.spatial,
    Coordinates.temporal,e]

theorem neighbor_cell (p : g.Repeats L X) (q : f.Repeats L Y)
    (s : CompleteGrid g f c B β) (h : 0 < c) (x : Vert L L n) (u : Point) :
    cell hl D Ω z (root x + (0,u)) =
      cell hl D Ω z (root (project L L n (root x + (0,u)))) := by
  obtain ⟨d,r⟩ := chosen_root (N := L) (M := L) (T := n) (root x + (0,u))
  have a : (Energy.stride n L L d).1 = 0 := by
    rw [project_neighbor] at r
    have e := congrArg Prod.fst r
    simp only [root,Prod.fst_add,Prod.snd_add,add_zero] at e
    omega
  refine sum_congr rfl fun i _ => ?_
  conv_lhs => rw [← r,D.shift_value p q n d s h,data_period hl Ω z i d a]

theorem patch_sum (p : g.Repeats L X) (q : f.Repeats L Y)
    (s : CompleteGrid g f c B β) (h : 0 < c) :
    (∑ x : Vert L L n, ∑ t ∈ hood (root x), cell hl D Ω z ((root x).1,t)) =
      225 * ∑ x : Vert L L n, cell hl D Ω z (root x) := by
  simp only [hood_translate _ (cell hl D Ω z)]
  refine Eq.trans ?_ (hood_sum (fun x : Vert L L n => cell hl D Ω z (root x)))
  exact sum_congr rfl fun x _ => sum_congr rfl fun _ _ => neighbor_cell hl Ω z p q s h x _

def sitesEquiv (L n : ℕ) [NeZero L] [NeZero n] : Vert L L n ≃ Fin n × Sites L where
  toFun x := (⟨x.2.2.val,ZMod.val_lt _⟩,⟨x.1.val,ZMod.val_lt _⟩,
    ⟨x.2.1.val,ZMod.val_lt _⟩)
  invFun y := (y.2.1.val,y.2.2.val,y.1.val)
  left_inv x := by simp
  right_inv y := by
    rcases y with ⟨i,j,k⟩
    simp [ZMod.val_natCast_of_lt i.isLt,ZMod.val_natCast_of_lt j.isLt,
      ZMod.val_natCast_of_lt k.isLt]

theorem sites_sum (f : Fin n → Site → ℝ) :
    (∑ j, ∑ v : Sites L, f j (liftSite v)) =
      ∑ x : Vert L L n, f (sitesEquiv L n x).1 (root x).2 := by
  have e := ((sitesEquiv L n).sum_comp (fun z : Fin n × Sites L => f z.1 (liftSite z.2))).symm
  rw [Fintype.sum_prod_type] at e
  exact e

end KSVacuum.Haar.Forest.Rect.TreeChart.Twisted
