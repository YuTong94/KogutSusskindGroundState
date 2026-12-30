import KSVacuum.WeakMaxwellRecover

/-!
# Exact telescoping of twisted block readings on arbitrary potential gradients
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.TreeChart.Twisted

open Oscillator.Colour
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow
variable {k N M T n m l : ℕ}

def difference (φ : Energy.Lattice → ℍ) (e : Index) :=
  φ (Energy.Flow.tip e) - φ (origin e)

variable (φ : Energy.Lattice → ℍ) (u : Energy.Lattice) (i : Fin 3)

theorem telescope_ray (r : ℕ) :
    (ray (difference φ) u i r).sum = φ (hop u i r) - φ u := by
  induction r generalizing u with
  | zero => simp [ray,hop_zero]
  | succ r ih =>
    rw [ray,List.sum_cons,ih,hop_add,add_comm (1:ℤ),Nat.cast_succ]
    change (φ (hop u i 1) - φ u) + _ = _
    abel

theorem telescope_signed (d : ℤ) :
    (signedRay (difference φ) u i d).sum = φ (hop u i d) - φ u := by
  cases d with
  | ofNat r => exact telescope_ray φ u i r
  | negSucc r =>
    rw [signedRay,reverse_sum,telescope_ray,hop_add,
      show Int.negSucc r + ((r+1:ℕ):ℤ) = 0 by omega,hop_zero,neg_sub]

theorem telescope_spur (a b : ℤ) :
    spur (difference φ) u a b = φ (hop (hop u 0 a) 1 b) - φ u := by
  rw [spur,telescope_signed,telescope_signed]
  abel

theorem hop_interchange (j : Fin 3) (a b : ℤ) :
    hop (hop u i a) j b = hop (hop u j b) i a := by
  fin_cases i <;> fin_cases j <;> simp [hop,add_right_comm]

theorem telescope_bypass (a b d : ℤ) :
    bypass (difference φ) u i a b d = φ (hop u i d) - φ u := by
  rw [bypass,telescope_spur,telescope_signed,telescope_spur,
    hop_interchange (hop u 0 a) 1 i b d,hop_interchange u 0 i a d]
  abel

variable (P : Mesh k N M T n m l)

theorem blockTip :
    hop (blockOrigin P u) i (blockSpan P u i) = blockOrigin P (hop u i 1) := by
  have t := (P.time.axis.span u.1).1
  have a := (P.east.axis.span u.2.1).1
  have b := (P.north.axis.span u.2.2).1
  fin_cases i <;> simp [blockOrigin,hop,blockSpan] <;> omega

theorem readCover_difference :
    readCover P (difference φ) = difference (φ ∘ blockOrigin P) := by
  let : NeZero k := ⟨by have := P.east.large; omega⟩
  funext e
  simp only [readCover,telescope_bypass,blockTip,avg_const]
  rfl

end KSVacuum.Haar.Forest.Rect.TreeChart.Twisted
