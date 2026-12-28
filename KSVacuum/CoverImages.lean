import KSVacuum.CoverSymbol

/-!
# The literal periodized matrix with rotation on every image

For a seam angle θ use s = θ/T. An image with displacement j relative
to the local displacement picks up the phase exp(i j s) if T divides j.
-/

noncomputable section
open Finset Real Filter Topology
namespace KSVacuum.CircleLog
open Uneven.Slab

variable {T U n : ℕ} {α b c a M s t : ℝ} {f g : ℝ → ℂ}
variable {I : Type} {H : ℤ → Square I}

def images (T : ℕ) (s : ℝ) (z : ℤ → ℂ) (d : ℤ) :=
  ∑' m, if (T:ℤ) ∣ d+m then character (d+m) s * z m else 0

theorem mean_images (h : 0 < T) (s : ℝ) {z : ℤ → ℂ} (ha : 0 ≤ α)
    (l : Summable (cost α z)) (d : ℤ) :
    mean T s (fun t => character d t * scalar z t) = images T s z d := by
  let g := fun (i : Fin T) m => character d (angle s i) * (character m (angle s i) * z m)
  have e (i : Fin T) : Summable (g i) :=
    (scalar_sum ha l (angle s i)).mul_left _
  have b (i : Fin T) : character d (angle s i) * scalar z (angle s i) = ∑' m, g i m :=
    ((scalar_sum ha l (angle s i)).tsum_mul_left _).symm
  have p : Summable (fun m => ∑ i, g i m) := summable_sum (fun i _ => e i)
  rw [mean]
  simp_rw [b]
  rw [← Summable.tsum_finsetSum (fun i _ => e i),← p.tsum_mul_left,images]
  apply tsum_congr
  intro m
  calc
    _ = mean T s (character (d+m)) * z m := by
      rw [mean,mul_assoc,Finset.sum_mul]
      simp only [g,← mul_assoc,char_mul]
    _ = _ := by rw [mean_character h,ite_mul,zero_mul]

def twisted (T : ℕ) (s : ℝ) (H : ℤ → Square I) : Square (Space I T) :=
  Matrix.of fun i j => images T s (fun m => H m i.1 j.1) ((i.2.val:ℤ) - j.2.val)

theorem periodize [Fintype I] (h : 0 < T) (s : ℝ) (ha : 0 ≤ α) (l : Localized α M H) :
    twisted T s H = circle T s (symbol H) := by
  ext i j
  exact (mean_images h s ha (l.entry i.1 j.1) _).symm

theorem period_det [Fintype I] [DecidableEq I] (h : 0 < T) (s : ℝ)
    (ha : 0 ≤ α) (l : Localized α M H) :
    (twisted T s H).det = ∏ i : Fin T, (symbol H (angle s i)).det := by
  rw [periodize h s ha l,circle_det h]

end KSVacuum.CircleLog
