import KSVacuum.CoverKernelSemigroupElectric
import KSVacuum.CoverKernelSemigroupDiagonal
import KSVacuum.HeatSlope

/-!
# Strong right derivative of the free electric evolution
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro.Evolution
open Haar Tensor

variable {N m n : ℕ} (hn : 0 < N) {u v w : Hilbert N}
variable {x : ℝ} (hx : 0 < x) {d : ℕ → ℝ} (h : ∀ k, 0 < d k)
  (hd : Tendsto d atTop (𝓝 0))

include hn hd

theorem electric_zero (v : Hilbert N) :
    Tendsto (fun k => electric (h k) v) atTop (𝓝 v) := by
  apply diagonal_limit hn (v := v)
  intro n i
  refine ⟨fun k => exp (-d k * (PW.energy i/2)),1,fun k => ⟨(exp_pos _).le,
    exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (h k).le) (half_energy_nonneg i))⟩,?_,fun k => electric_coeff _ _ _,?_⟩
  · simpa only [neg_zero,zero_mul,exp_zero] using (hd.neg.mul_const (PW.energy i/2)).rexp
  rw [Complex.ofReal_one,one_mul]

theorem electric_limit {f : ℕ → Hilbert N} (s : Tendsto f atTop (𝓝 v)) :
    Tendsto (fun k => electric (h k) (f k)) atTop (𝓝 v) := by
  have b := (tendsto_iff_norm_sub_tendsto_zero.mp s)
  have j : Tendsto (fun k => electric (h k) (f k-v)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun _ => norm_nonneg _) (fun k => electric_norm hn (h k) _) b)
  simpa only [map_sub,sub_add_cancel,zero_add] using j.add (electric_zero hn h hd v)

theorem free_derivative (e : ∀ n (i : Multi N n),
    coeff i w = ((x*(PW.energy i/2):ℝ):ℂ) * coeff i v) :
    Tendsto (fun k => (d k)⁻¹ • (v - electric (mul_pos hx (h k)) v)) atTop (𝓝 w) := by
  apply diagonal_limit hn (v := v)
  intro n i
  let r := x*(PW.energy i/2)
  refine ⟨fun k => Problem.heatSlope r (d k),r,fun k =>
    Problem.slope_range (mul_nonneg hx.le (half_energy_nonneg i)) (h k),
    Problem.slope_limit h hd r,?_,e n i⟩
  intro k
  change coeff i ((d k)⁻¹ • (v - electric (mul_pos hx (h k)) v)) =
    (Problem.heatSlope r (d k):ℂ) * coeff i v
  rw [coeff_scale,coeff_sub,electric_coeff,Problem.heatSlope,
    show -(x*d k)*(PW.energy i/2) = -d k*r from by unfold r; ring,
    Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_one]
  ring

end KSVacuum.Physical.PW.Micro.Evolution
