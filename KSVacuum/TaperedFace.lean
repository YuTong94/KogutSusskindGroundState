import KSVacuum.SquareFace

/-!
# The plaquette margin survives the taper with a quadratic loss
-/

noncomputable section
open Set NormedSpace
open scoped Quaternion
namespace KSVacuum.Bands.Geometry
open Haar

variable {r s t d e : ℝ} {u v : GroupQ}

variable {ι V : Type} {U W : ι → GroupQ} {b : ι → ℝ}

def attenuate (b : ι → ℝ) (U : ι → GroupQ) (i : ι) := taper (b i) (U i)

theorem tapered_difference {a u c v : ℍ} (hs : s ∈ Icc (0:ℝ) 1)
    (hu : ‖a - 1 - s • (u - 1)‖ ≤ d)
    (hv : ‖c - 1 - s • (v - 1)‖ ≤ e) :
    ‖a-c‖ ≤ ‖u-v‖ + (d+e) := by
  rw [show a-c = s • (u-v)+((a-1-s • (u-1))-(c-1-s • (v-1))) by
    simp only [smul_sub]; abel]
  exact (norm_add_le _ _).trans (add_le_add (contract hs _)
    ((norm_sub_le _ _).trans (add_le_add hu hv)))

namespace Face
variable (f : Face ι)

def Gentle (b : ι → ℝ) (r : ℝ) :=
  ∀ i ∈ f.edges, ∀ j ∈ f.edges, |b i - b j| ≤ r

theorem taper_bound
    (hU : ∀ i ∈ f.edges, ‖reprQ (U i) - 1‖ ≤ r)
    (hb : ∀ i, b i ∈ Icc (0:ℝ) 1) (h : f.Gentle b r) :
    f.error (attenuate b U) ≤ f.error U + 72*r^2 := by
  have a : f.a ∈ f.edges := by simp [edges]
  have m : f.b ∈ f.edges := by simp [edges]
  have c : f.c ∈ f.edges := by simp [edges]
  have z : f.d ∈ f.edges := by simp [edges]
  have j := pair_error (hU f.a a) (hU f.b m) (hb f.a) (hb f.a) (hb f.b)
    (h _ a _ a) (h _ m _ a)
  have k := pair_error (hU f.c c) (hU f.d z) (hb f.a) (hb f.c) (hb f.d)
    (h _ c _ a) (h _ z _ a)
  rw [show 72*r^2 = 36*r^2+36*r^2 by ring]
  exact tapered_difference (hb f.a) j k

end Face
end KSVacuum.Bands.Geometry
