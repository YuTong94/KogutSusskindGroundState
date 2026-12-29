import KSVacuum.EllipticCoverSpectrumRadial

/-!
# The full stiffness and its two time-local coefficients on the infinite grid
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open MeasureTheory Filter LinearMap
open scoped InnerProductSpace ComplexConjugate Topology
variable {n b d k N m L : ℕ} {i j : ℤ}
namespace Exhaustion

variable {A : ℕ → ℝ} {φ : ℝ → ℝ} {c D H p : ℝ} {U : PlaneC} {x y : ℤ}
namespace Spectrum

def sign (n : ℕ) : ℝ := if Even n then 2 else -2

theorem sign_bound (n : ℕ) : |sign n| ≤ 2 := by unfold sign; split <;> norm_num

theorem stiffness (hc : 0 < c) (t : ℝ) :
    Series c (fun n => spectralWeight c t n) (fun p => Slab.stiffness c p t) :=
  fun _ hp => stiffness_series hc hp t

theorem stiff_bound (hc : 0 < c) {t : ℝ} (ht : t ∈ Set.Icc (-1:ℝ) 1) (n : ℕ) :
    |spectralWeight c t n| ≤ 8/c := by
  rw [abs_of_nonneg (spectralWeight_nonneg hc ht n),spectralWeight,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hc.le
  split <;> linarith [ht.1,ht.2]

theorem cosh_series (hc : 0 < c) : Series c (fun _ => 2) (slopeCosh c) := by
  intro p hp
  have a := (stiffness_series hc hp 0).mul_left (c/2)
  have d : c/2 * Slab.stiffness c p 0 = slopeCosh c p := by
    linarith [stiffness_split hc hp 0]
  rw [d] at a
  refine a.congr_fun fun n => ?_
  simp only [spectralWeight,add_zero,sub_zero,ite_self]
  rw [← mul_div_assoc]
  congr 1
  field_simp
  norm_num

theorem damp_series (hc : 0 < c) : Series c sign (slopeDamp c) := by
  intro p hp
  have b := ((stiffness_series hc hp 1).mul_left (c/2)).sub (cosh_series hc hp)
  have d : c/2 * Slab.stiffness c p 1 - slopeCosh c p = slopeDamp c p := by
    linarith [stiffness_split hc hp 1]
  rw [d] at b
  refine b.congr_fun fun n => ?_
  simp only [spectralWeight,sign]
  rw [← mul_div_assoc,← sub_div]
  congr 1
  split <;> field_simp <;> ring

def stiff (k : ℕ) (c t : ℝ) : PlaneC → PlaneC :=
  Spectrum.apply k c (fun n => spectralWeight c t n)
def onSite (k : ℕ) (c : ℝ) : PlaneC → PlaneC := Spectrum.apply k c (fun _ => 2)
def adjacent (k : ℕ) (c : ℝ) : PlaneC → PlaneC := Spectrum.apply k c sign

theorem stiff_limit {F : ℕ → PlaneC} {t : ℝ} (hc : 0 < c) (ht : t ∈ Set.Icc (-1:ℝ) 1)
    (hb : ∀ d, Bounded (F d) H)
    (h : ∀ x y, Tendsto (fun d => F d x y) atTop (𝓝 (U x y))) (k : ℕ) (x y : ℤ) :
    Tendsto (fun d => stiff k c t (F d) x y) atTop (𝓝 (stiff k c t U x y)) :=
  result_limit hc (stiff_bound hc ht) hb h k x y

end Spectrum

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
