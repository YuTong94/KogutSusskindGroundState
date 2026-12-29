import KSVacuum.CoverKernelMicroSequence
import KSVacuum.CoverKernelMicroInitial
import KSVacuum.VarianceSymmetryTransfer

/-!
# Replacing the finite microscopic scalar and list by their common cover limits
-/

noncomputable section
open Filter Topology Finset Real MeasureTheory
open scoped ContDiff Classical Quaternion ENNReal
namespace KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice

open Physical Physical.PW.Micro

open Atlas Linearized TreeChart TreeChart.Series
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms Perturbed.Variance.Roots
open Exhaustion hiding origin

variable {N M T N' M' T' j d L : ℕ} [NeZero N] [NeZero M] [NeZero T]
  [NeZero N'] [NeZero M'] [NeZero T']
  {r c R δ μ E ν D : ℝ} {K : ℕ → ℕ → ℝ}

namespace RootBounds
variable (h : RootBounds r c R δ μ E ν D K)
include h

variable {a η₀ : ℝ} (fit : FitsWindow N M T L) (pa : 0 < a) (u : a ≤ 1)

include fit pa u in
theorem scalar_bound :
    |initialScalar (anchor N M T r c) a c - initialScalar (constant r c) a c| ≤
      4 * D * exp (-replicationRate μ ν * L) := by
  rw [initialScalar,initialScalar,sub_sub_sub_cancel_left,abs_sub_comm,correctionScalar,
    correctionScalar,← sum_sub_distrib]
  have p := replicationRate_pos h.rate h.crossRate
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ range 4, D * exp (-replicationRate μ ν * L) := by
      apply sum_le_sum
      intro i hi
      rw [← mul_sub,abs_mul,abs_of_nonneg (pow_nonneg pa.le _)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ pa.le u)).trans
        ((h.comparisons fit (mem_range.mp hi)).scalar_close p)
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]; norm_num [mul_assoc]

def coverPrice (R δ μ E D : ℝ) (K : ℕ → ℕ → ℝ) :=
  4*D + transferPrice 1 (tensorRate μ) (tensorPrice 1 R δ μ E K)
    (replicationPrice 1 R δ E D K)

theorem coverPrice_nonneg : 0 ≤ coverPrice R δ μ E D K :=
  add_nonneg (mul_nonneg (by norm_num) h.crossPrice)
    (transferPrice_nonneg 1 _ _ (tensorRate_pos h.rate))

variable {X Y : ℕ} [NeZero X] [NeZero Y] {B β : ℝ} (V : GridLevel X Y c B β)
  (p : 0 < η₀) (m : η₀ ≤ entryRate (tensorRate μ) (replicationRate μ ν))
  (b : logBox η₀ a ≤ L) (f : FitsWindow V.N V.M V.T L)
include pa u p m b f

theorem transfer (U : V.Links) :
    |(initialScalar (anchor V.N V.M V.T r c) a c * V.sites -
        V.energy (jets V.N V.M V.T r c L) a U) -
      (initialScalar (constant r c) a c * V.sites - V.energy (entries r c) a U)| ≤
      coverPrice R δ μ E D K * V.sites * a^4 := by
  have g := replicationRate_pos h.rate h.crossRate
  have near : EntryClose (jets V.N V.M V.T r c L) (entries r c)
      L (replicationRate μ ν) (replicationPrice 1 R δ E D K) :=
    (h.comparisons f (by decide : 0 < 4)).close g
  have s : |initialScalar (anchor V.N V.M V.T r c) a c * V.sites -
      initialScalar (constant r c) a c * V.sites| ≤
        4*D*V.sites*exp (-replicationRate μ ν * L)/a := by
    rw [← sub_mul,abs_mul,abs_of_nonneg V.sites_nonneg,mul_right_comm (4*D)]
    exact (mul_le_mul_of_nonneg_right (h.scalar_bound f pa u) V.sites_nonneg).trans
      (le_div_self (mul_nonneg ((abs_nonneg _).trans (h.scalar_bound f pa u)) V.sites_nonneg)
        pa u)
  have t := near.transfer_four U V.D a (tensorRate_pos h.rate)
    (h.bounded f).admissible h.cover.admissible (by decide : 0 < 1) pa (by simpa using u)
    p g m b (mul_nonneg (by norm_num) h.crossPrice) s
  simp only [Nat.cast_one,one_mul] at t
  exact t

end RootBounds

end KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
