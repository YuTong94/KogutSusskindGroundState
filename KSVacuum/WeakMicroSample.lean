import KSVacuum.WeakGaussianCoordinates
import KSVacuum.WeakMaxwellContinuous
import KSVacuum.MicroQuadraticUnit

/-!
# Centered periodic approximations to a twisted microscopic field
-/

noncomputable section
open Filter Topology Finset Real MeasureTheory
open scoped Classical Quaternion unitInterval ENNReal
namespace KSVacuum.Weak.Gaussian.Micro

open Haar Physical Physical.MicroEuler Haar.Forest.Rect Haar.Forest.Rect.TreeChart
open Uneven Uneven.Slab Uneven.Slab.Elliptic Exhaustion Energy Energy.Flow
open PeriodicGrid.Forms (output prescribed)

variable {N n T : ℕ} [NeZero N] [NeZero n] [NeZero T] (hn : 0 < N)
  (Ω : GroupQ) (z : Coordinates.Space hn (Fin n)) (a : Fin 3)
  {c γ J K B β : ℝ} {D : Responses identityAxis identityAxis c}

open Fin.CommRing

/-- Repeat the lifted field on the centered representatives of a longer
clock. The spatial periods are unchanged. -/
def sampled (T : ℕ) [NeZero T] : PeriodicGrid.Forms.Data T N N :=
  fun i => Twisted.data hn Ω z a ((ZMod.finEquiv T i.1).valMinAbs,i.2.1,
    i.2.2.1.val,i.2.2.2.val)

theorem site (u v : ℤ) : Coordinates.index hn
    ((u : ZMod N).val,(v : ZMod N).val) = Coordinates.index hn (u,v) := by
  simp only [Coordinates.index,← Slices.coord_cast,Int.cast_natCast,ZMod.natCast_zmod_val]

theorem sampled_at (t u v : ℤ) (d : Fin 3) :
    prescribed (sampled hn Ω z a T) (t,d,u,v) =
      Twisted.data hn Ω z a ((t:ZMod T).valMinAbs,d,u,v) := by
  rw [PeriodicGrid.Forms.prescribed_at]
  simp only [sampled,map_intCast,Twisted.data,Twisted.letter,
    Coordinates.spatial,Coordinates.temporal,site hn]

omit [NeZero N] [NeZero n] [NeZero T] in
theorem centered (t : ℤ) :
    ∀ᶠ r : ℕ in atTop, (t : ZMod (r+1)).valMinAbs = t := by
  filter_upwards [eventually_ge_atTop (2*t.natAbs)] with r hr
  exact (ZMod.valMinAbs_spec _ _).mpr ⟨rfl,by constructor <;> omega⟩

theorem sampled_limit (e : Index) :
    Tendsto (fun r : ℕ => prescribed (sampled hn Ω z a (r+1)) e)
      atTop (𝓝 (Twisted.data hn Ω z a e)) := by
  rcases e with ⟨t,d,u,v⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [centered t] with r hr
  rw [sampled_at,hr]

theorem value_limit (s : Assignment D γ J K) (p : 0 < γ) (v : Energy.Lattice) :
    Tendsto (fun r : ℕ => D.value v (prescribed (sampled hn Ω z a (r+1))))
      atTop (𝓝 (D.value v (Twisted.data hn Ω z a))) := by
  refine ((s.weight v).pair_tendsto (b := fun r : ℕ => prescribed (sampled hn Ω z a (r+1)))
    p (norm_nonneg z) (sampled_limit hn Ω z a) ?_).re
  refine Eventually.of_forall fun r i => ?_
  rw [PeriodicGrid.Forms.prescribed_at]
  exact (Twisted.data_bound hn Ω z a _).trans (le_mul_of_one_le_right (norm_nonneg _)
    (Real.one_le_exp (mul_nonneg (half_pos p).le (root_nonneg _ _))))

end KSVacuum.Weak.Gaussian.Micro
