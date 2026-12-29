import KSVacuum.CoverKernelReflectBalance
import KSVacuum.RegularUpperHolderUnequal
import KSVacuum.CoverKernelReflectCycle

/-!
# Disjoint equal marked strips and arbitrary gaps in a longer cylinder
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Classical ENNReal Quaternion InnerProductSpace
namespace KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
open Physical.PW.Micro
open Function (uncurry)

namespace Cut

variable {N M T t J m w : ℕ} [NeZero N] [NeZero M] [NeZero T] [NeZero t] [NeZero J] [NeZero m]
  {K : Layer N M → Layer N M → ℝ} {r : ZMod J → Option Bool}
  (D : Cut T J (fun i => width w (r i))) (E : Cut t (2*m) (fun _ => w))
  (g : ((2*m:ℕ):ℝ) ≤ (T:ℝ)/(w+1))

include g

theorem unequal (p : PlaneKernel K) (F : Strip N M w → ℝ) (h : BoundedMark F) :
    markedMass K (D.test (fun i => orient (r i) F)) ≤
      markedMass K (E.test (alternate F)) ^ (((occupied r).card:ℝ)/((2*m:ℕ):ℝ)) *
      torusMass K T ^ (1 - ((occupied r).card:ℝ)/((T:ℝ)/(w+1))) := by
  rw [D.marked_cycle _ p.kernel.mark (fun i => h.orient _),
    E.alternating_mass p F h,mass_cycle p.kernel.continuous]
  exact unequal_cycle (planeLaw N M) m T (D.pattern_long g) (occupied r) g
    D.pattern_balance (strip_mark p.kernel.mark h) p.transfer
    (occupied_kernel r p F) (vacant_kernel r p F)

omit [NeZero N] [NeZero M] in
theorem finer_unequal {X Y : ℕ} [NeZero X] [NeZero Y]
    {L : Layer X Y → Layer X Y → ℝ} (p : PlaneKernel L) (S : Across X Y N M)
    (F : Strip N M w → ℝ) (h : BoundedMark F) :
    markedMass L (D.test (fun i => orient (r i) F ∘ S.read)) ≤
      markedMass L (E.test (fun i => alternate F i ∘ S.read)) ^
        (((occupied r).card:ℝ)/((2*m:ℕ):ℝ)) *
      torusMass L T ^ (1 - ((occupied r).card:ℝ)/((T:ℝ)/(w+1))) := by
  simp_rw [S.orient_read,S.alternate_read]
  exact D.unequal E g p _ (h.comp S.measurable)

end Cut

end KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
