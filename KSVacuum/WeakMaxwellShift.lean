import KSVacuum.WeakMaxwellFlatRead
import KSVacuum.CoverKernelSpanTimeMove

/-!
# Shifts and colour changes commute with the additive map on the cover
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.TreeChart.Twisted

open Oscillator.Colour
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow
variable {k N M T n m l : ℕ}

variable (u d : Energy.Lattice) (i : Fin 3)

theorem hop_translate (a : ℤ) : hop (u+d) i a = hop u i a + d := by
  fin_cases i <;> simp [hop,add_right_comm] <;> rfl

variable {A B : Index → ℍ} {d} {R : ℍ →ₗ[ℝ] ℍ}
  (h : ∀ e, A (Energy.offset d e) = R (B e))
include h

theorem moved_ray (r : ℕ) : (ray A (u+d) i r).sum = R (ray B u i r).sum := by
  induction r generalizing u with
  | zero => simp [ray]
  | succ r ih =>
    rw [ray,ray,List.sum_cons,List.sum_cons,map_add,hop_translate,ih]
    exact congrArg (· + _) (h (slotAt u i))

theorem moved_signed (r : ℤ) :
    (signedRay A (u+d) i r).sum = R (signedRay B u i r).sum := by
  cases r with
  | ofNat r => exact moved_ray u i h r
  | negSucc r => rw [signedRay,signedRay,reverse_sum,reverse_sum,hop_translate,moved_ray _ _ h,map_neg]

theorem moved_spur (a b : ℤ) : spur A (u+d) a b = R (spur B u a b) := by
  simp only [spur,hop_translate,moved_signed _ _ h,map_add]

theorem moved_bypass (a b r : ℤ) : bypass A (u+d) i a b r = R (bypass B u i a b r) := by
  simp only [bypass,hop_translate,moved_spur _ h,moved_signed _ _ h,map_add,map_sub]

variable (P : Mesh k N M T n m l)
variable {z : Energy.Lattice} (moved : Mesh.TimeMove P z d)
include moved

omit h in
theorem moved_origin : blockOrigin P (u + z) = blockOrigin P u + d := by
  simp only [blockOrigin,Prod.fst_add,Prod.snd_add,moved.east,moved.north,moved.time]
  rfl

omit h in
theorem moved_span : blockSpan P (u+z) i = blockSpan P u i := by
  simp only [blockSpan,Prod.fst_add,Prod.snd_add,add_right_comm _ z.1,
    add_right_comm _ z.2.1,add_right_comm _ z.2.2,
    moved.east,moved.north,moved.time,add_sub_add_right_eq_sub]

theorem moved_read (e : Index) :
    readCover P A (Energy.offset z e) = R (readCover P B e) := by
  simp only [readCover,offset_origin,show (Energy.offset z e).2.1 = e.2.1 from rfl,
    moved_origin _ P moved,moved_span _ _ P moved,moved_bypass _ _ h,avg,map_smul,map_sum]

end KSVacuum.Haar.Forest.Rect.TreeChart.Twisted
