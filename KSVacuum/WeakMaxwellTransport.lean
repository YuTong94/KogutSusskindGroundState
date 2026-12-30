import KSVacuum.WeakMaxwellPath

/-!
# Composition and reversal of paths carrying different sheet gauges
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.TreeChart.Twisted

open Weak
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow

variable (A : Index → ℍ) (u v : Energy.Lattice) (e : Index) (i : Fin 3)

local instance : NormedAlgebra ℚ ℍ := .restrictScalars ℚ ℝ _

theorem reverse_cons (x : ℍ) (p : List ℍ) :
    reverseAngles (x::p) = reverseAngles p ++ [-x] := by
  simp [reverseAngles]

theorem reverse_sum (p : List ℍ) : (reverseAngles p).sum = -p.sum := by
  induction p with
  | nil => simp [reverseAngles]
  | cons x p h => rw [reverse_cons,List.sum_append,List.sum_singleton,h,List.sum_cons,neg_add_rev]

theorem word_append (p q : List ℍ) : word (p++q) = word p * word q := by
  simp [word]

theorem word_single (x : ℍ) : word [x] = NormedSpace.exp ((1/2:ℝ) • x) := by
  simp [word]

theorem reverse_word (p : List ℍ) : word (reverseAngles p) = (word p)⁻¹ := by
  induction p with
  | nil => simp [reverseAngles,word]
  | cons x p h =>
    rw [reverse_cons,word_append,h,word_single,smul_neg,NormedSpace.exp_neg,
      show x::p = [x]++p from rfl,word_append,word_single,mul_inv_rev]

/-- Endpoint gauges allow consecutive paths to lie on different sheets. -/
def Tracks (H : Energy.Lattice → GroupQ) (u v : Energy.Lattice) (p : List ℍ) (g : GroupQ) :=
  word p = reprQ (H u * g * (H v)⁻¹)

variable {u v} {w : Energy.Lattice} {H : Energy.Lattice → GroupQ} {p q : List ℍ} {g h : GroupQ}

theorem Tracks.nil (H : Energy.Lattice → GroupQ) (u : Energy.Lattice) : Tracks H u u [] 1 := by
  simp [Tracks,word]

theorem Tracks.join (a : Tracks H u v p g) (b : Tracks H v w q h) :
    Tracks H u w (p++q) (g*h) := by
  unfold Tracks at *
  rw [word_append,a,b,← map_mul]
  simp [mul_assoc]

theorem repr_inverse (p : GroupQ) : reprQ p⁻¹ = (reprQ p)⁻¹ := Unitary.coe_inv p

theorem Tracks.reverse (a : Tracks H u v p g) :
    Tracks H v u (reverseAngles p) g⁻¹ := by
  unfold Tracks at *
  rw [reverse_word,a,show H v * g⁻¹ * (H u)⁻¹ = (H u * g * (H v)⁻¹)⁻¹ by
    simp [mul_assoc]]
  rw [repr_inverse]

end KSVacuum.Haar.Forest.Rect.TreeChart.Twisted
