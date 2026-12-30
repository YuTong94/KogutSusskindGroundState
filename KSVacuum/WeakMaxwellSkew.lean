import KSVacuum.WeakMaxwellAdd
import KSVacuum.WeakMaxwellTelescope

/-!
# The additive map preserves skew tangents and the quotient readout
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.TreeChart.Twisted

open Oscillator.Colour
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow
variable {k N M T n m l : ℕ}
variable (P : Mesh k N M T n m l)

def projectReal : ℍ →ₗ[ℝ] ℍ where
  toFun q := q.re • (1:ℍ)
  map_add' x y := by rw [Quaternion.re_add,add_smul]
  map_smul' a x := by simp [smul_smul]

theorem readCover_skew {W : Index → ℍ} (h : ∀ e, (W e).re = 0) (e : Index) :
    (readCover P W e).re = 0 := by
  have v : ∀ i, (0 : Index → ℍ) (Energy.offset 0 i) = projectReal (W i) :=
    fun i => by simp [projectReal,h]
  have t : Mesh.TimeMove P 0 0 := ⟨by simp,by simp,by simp⟩
  have b := moved_read v P t e
  rw [← coverMap_apply,map_zero] at b
  simpa [projectReal] using (congrArg (fun q : ℍ => q.re) b.symm)

theorem read_skew (Ω : GroupQ) {A : Edge N M T → ℍ} (sk : Linearized.Skew A) :
    Linearized.Skew (read P Ω A) :=
  fun e => readCover_skew P (W := unfoldField Ω A)
    (fun i => by rw [unfoldField,turn_re]; exact sk _) (slotAt (root e.1) e.2)

open QuotientVolume
variable [NeZero N] [NeZero T] [NeZero n] [NeZero l]

theorem fromCircle_read (Q : Mesh k N N T n n l) (Ω : GroupQ) (A : Circle.Data N T) :
    fromCircle (readCircle Q Ω A) = read Q Ω (fromCircle A) :=
  fromCircle_to _ (read_skew Q Ω (fromCircle_skew A))

end KSVacuum.Haar.Forest.Rect.TreeChart.Twisted
