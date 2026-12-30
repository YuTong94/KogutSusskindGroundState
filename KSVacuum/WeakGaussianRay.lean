import KSVacuum.WeakMaxwellRead

/-!
# A detour depends only on the time slab between its two endpoints
-/

noncomputable section
open Real Finset MeasureTheory
open scoped Classical ENNReal
namespace KSVacuum.Weak.Gaussian

open Haar Haar.Forest Haar.Forest.Rect Atlas
open Haar.Forest.Rect.Mesh
open scoped Quaternion ContDiff
namespace Cells


open TreeChart.Twisted
open Uneven.Slab.Elliptic.Exhaustion hiding ray
variable {A B : Index → ℍ} {l r : ℤ}
  (agree : ∀ p : Index, l ≤ p.1 ∧ p.1 ≤ r → A p = B p)
include agree

theorem same_ray (v : Energy.Lattice) (i : Fin 3) (n : ℕ)
    (a : l ≤ v.1 ∧ v.1 ≤ r) (b : l ≤ (hop v i n).1 ∧ (hop v i n).1 ≤ r) :
    ray A v i n = ray B v i n := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    rw [ray,ray,agree _ a,ih (hop v i 1)]
    · fin_cases i <;> simp [hop] at b ⊢ <;> omega
    rw [hop_add,add_comm (1:ℤ),← Nat.cast_succ]
    exact b

theorem same_signed (v : Energy.Lattice) (i : Fin 3) (n : ℤ)
    (a : l ≤ v.1 ∧ v.1 ≤ r) (b : l ≤ (hop v i n).1 ∧ (hop v i n).1 ≤ r) :
    signedRay A v i n = signedRay B v i n := by
  cases n with
  | ofNat n => exact same_ray agree v i n a b
  | negSucc n =>
    rw [signedRay,signedRay,same_ray agree _ i _ b]
    rw [hop_add,show Int.negSucc n + ((n+1 : ℕ):ℤ) = 0 by omega,hop_zero]
    exact a

theorem same_spur (v : Energy.Lattice) (x y : ℤ) (a : l ≤ v.1 ∧ v.1 ≤ r) :
    spur A v x y = spur B v x y := by
  rw [spur,spur,same_signed agree v 0 x a (by simpa [hop] using a),
    same_signed agree (hop v 0 x) 1 y (by simpa [hop] using a) (by simpa [hop] using a)]

theorem same_bypass (v : Energy.Lattice) (i : Fin 3) (x y n : ℤ)
    (a : l ≤ v.1 ∧ v.1 ≤ r) (b : l ≤ (hop v i n).1 ∧ (hop v i n).1 ≤ r) :
    bypass A v i x y n = bypass B v i x y n := by
  rw [bypass,bypass,same_spur agree _ _ _ a,same_spur agree _ _ _ b,same_signed agree]
  · simpa [hop] using a
  fin_cases i <;> simpa [hop] using b

end Cells

end KSVacuum.Weak.Gaussian
