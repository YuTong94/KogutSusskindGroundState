import KSVacuum.TaperedPair

/-!
# A face with two oriented length-two routes
-/

noncomputable section
open Set NormedSpace
open scoped Quaternion
namespace KSVacuum.Bands.Geometry
open Haar

variable {r s t d e : ℝ} {u v : GroupQ}

variable {ι V : Type} {U W : ι → GroupQ} {b : ι → ℝ}

structure Face (ι : Type) where
  a : ι
  b : ι
  c : ι
  d : ι

namespace Face
variable (f : Face ι)

def edges : Set ι := {f.a,f.b,f.c,f.d}

def error (U : ι → GroupQ) := ‖reprQ (U f.a * U f.b) - reprQ (U f.c * U f.d)‖

theorem change_pair {i j : ι}
    (hi : ‖reprQ (U i) - reprQ (W i)‖ ≤ r)
    (hj : ‖reprQ (U j) - reprQ (W j)‖ ≤ r) :
    ‖reprQ (U i * U j) - reprQ (W i * W j)‖ ≤ 2*r := by
  rw [map_mul,map_mul,two_mul]
  exact (norm_chain (repr_unit _).le (repr_unit _).le).trans (add_le_add hj hi)

theorem perturb (h : ∀ i ∈ f.edges, ‖reprQ (U i) - reprQ (W i)‖ ≤ r) :
    f.error U ≤ f.error W + 4*r := by
  have a := change_pair (h f.a (by simp [edges])) (h f.b (by simp [edges]))
  have c := change_pair (h f.c (by simp [edges])) (h f.d (by simp [edges]))
  let i := reprQ (U f.a * U f.b)
  let j := reprQ (U f.c * U f.d)
  let k := reprQ (W f.a * W f.b)
  let l := reprQ (W f.c * W f.d)
  change ‖i-k‖ ≤ _ at a
  change ‖j-l‖ ≤ _ at c
  change ‖i-j‖ ≤ ‖k-l‖ + _
  linarith [norm_sub_le_norm_sub_add_norm_sub i k j,
    norm_sub_le_norm_sub_add_norm_sub k l j,norm_sub_rev l j]

theorem same (h : ∀ i ∈ f.edges, U i = W i) : f.error U = f.error W := by
  rw [error,error,h f.a (by simp [edges]),h f.b (by simp [edges]),
    h f.c (by simp [edges]),h f.d (by simp [edges])]

end Face
end KSVacuum.Bands.Geometry
