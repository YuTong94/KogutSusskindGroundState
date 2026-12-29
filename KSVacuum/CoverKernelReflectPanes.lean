import KSVacuum.CoverKernelReflectCuts
import KSVacuum.CoverKernelReflectStrip
import KSVacuum.CoverKernelReflectDensity

/-!
# Decomposing the physical box into all closed strips
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Classical ENNReal Quaternion InnerProductSpace
namespace KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
open Physical.PW.Micro
open Function (uncurry)

namespace Cut

variable {N M T J : ℕ} {W : ZMod J → ℕ} (D : Cut T J W)
  (U : Edge N M T → GroupQ) (i : ZMod J)

abbrev Data (N M : ℕ) (W : ZMod J → ℕ) :=
  (ZMod J → Layer N M) × Tuples W (Layer N M) × Tuples (fun i => W i+1) (Frames N M)

def data : Data N M W :=
  (fun i => plane U (D.point i), fun i j => plane U (D.point i+↑j.succ.val),
    fun i j => normal U (D.point i+↑j.val))

def pane (z : Data N M W) (i : ZMod J) : Strip N M (W i) :=
  (withEnds (z.1 i) (z.1 (i+1)) (z.2.1 i),z.2.2 i)

def localStrip (i : ZMod J) (U : Edge N M T → GroupQ) : Strip N M (W i) :=
  (fun j => plane U (D.point i + ↑j.val),fun j => normal U (D.point i + ↑j.val))

theorem pane_data : pane (D.data U) i = D.localStrip i U := by
  refine Prod.ext ?_ rfl
  change withEnds (plane U (D.point i)) (plane U (D.point (i+1)))
    (fun j : Fin (W i) => plane U (D.point i+↑j.succ.val)) =
    (fun j => plane U (D.point i + ↑j.val))
  funext j
  refine Fin.cases ?_ (fun k => ?_) j
  · rw [ends_first,Fin.val_zero,Nat.cast_zero,add_zero]
  refine Fin.lastCases ?_ (fun t => ?_) k
  · rw [Fin.succ_last,ends_last,D.advance,Fin.val_last]
  rw [ends_inner]
  rfl

theorem pane_measurable : Measurable (fun z : Data N M W => pane z i) := by
  apply Measurable.prodMk
  · exact ends_measurable ((measurable_pi_apply _).comp measurable_fst)
      ((measurable_pi_apply _).comp measurable_fst)
      ((measurable_pi_apply _).comp measurable_snd.fst)
  exact (measurable_pi_apply _).comp measurable_snd.snd

variable [NeZero N] [NeZero M] [NeZero T] [NeZero J]

theorem data_law : MeasurePreserving D.data (product probability (Edge N M T))
    ((periodicLaw (planeLaw N M) J).prod ((tupleLaw W (planeLaw N M)).prod
      (tupleLaw (fun i => W i+1) (normalLaw N M)))) :=
  (measurePreserving_prodAssoc _ _ _).comp
    (((D.state_law (planeLaw N M)).prod (D.frame_law (normalLaw N M))).comp layers_law)

omit [NeZero N] [NeZero M] in
theorem strip_product (K : Layer N M → Layer N M → ℝ) :
    (∏ i, stripDensity K (D.localStrip i U)) = torus K U := by
  rw [torus,← D.order.prod_comp,Fintype.prod_sigma]
  unfold stripDensity
  refine prod_congr rfl fun j _ => prod_congr rfl fun k _ => ?_
  rw [back_twist]
  simp only [localStrip,Fin.val_castSucc,Fin.val_succ,Nat.cast_succ,← add_assoc]
  rfl

end Cut

end KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
