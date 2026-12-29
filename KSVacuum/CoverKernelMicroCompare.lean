import KSVacuum.CoverKernelMicroJets
import KSVacuum.VarianceSymmetryEntryCompare

/-!
# Comparison on a larger period for every microscopic tensor and scalar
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

/-- Translation invariance lets a single site represent every scalar in
each finite volume. Only the positive-order coefficients are extracted. -/
def anchor (N M T : ℕ) [NeZero N] [NeZero M] [NeZero T] (r c : ℝ) (j : ℕ) :=
  rootOrder r c (1 : Edge N M T → GroupQ) (j+1) 0

namespace RootBounds
variable (h : RootBounds r c R δ μ E ν D K)
include h

theorem constant_site (hj : j < 4) (x : Vert N M T) :
    rootOrder r c 1 (j+1) x = anchor N M T r c j := by
  have e := h.shift (j+1) hj 1 0 x ((trivial N M T).mono h.curvature.le)
  rw [zero_add] at e
  exact e.symm

theorem anchor_compare (hj : j < 4) (g : ParentTiling N M T N' M' T')
    (fit : FitsWindow N M T L) :
    |anchor N M T r c j - anchor N' M' T' r c j| ≤ D * exp (-replicationRate μ ν*L) := by
  have a := h.compare (j+1) hj g L fit 1 ((trivial N M T).mono h.curvature.le) 0
  have b : project N M T 0 = 0 := by simp [TreeChart.project]
  have d : project N' M' T' 0 = 0 := by simp [TreeChart.project]
  rw [b,d] at a
  exact a.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg (replicationRate_le h.rate h.crossRate))
      (Nat.cast_nonneg _))) h.crossPrice)

theorem jets_compare {J : ℕ} (g : ParentTiling N M T N' M' T')
    (fit : FitsWindow N M T L) (w : L ≤ J) :
    EntryClose (jets N M T r c L) (jets N' M' T' r c J)
      L (replicationRate μ ν) (replicationPrice 1 R δ E D K) := by
  intro j d hd _ v q a
  obtain ⟨u,t⟩ := hd.orders
  have b (X : Edge N M T → Color) (hx : ‖X‖ ≤ jetRadius R δ) :
      |chart N M T r c j v X - chart N' M' T' r c j v (g.angles X)| ≤ D * exp (-ν * L) := by
    have e : shiftedParent 1 (g.angles X) = shiftedParent 1 X ∘ g.edge := by funext i; rfl
    rw [chart,chart,e]
    exact h.compare j u g L fit _ (jet_curvature hx) v
  have z := g.lifted_entry v (h.influence u v) (h.influence u v) h.crossRate b fit le_rfl w q a
  refine z.trans (mul_le_mul ?_ (exp_le_exp.mpr ?_) (exp_pos _).le (finitePrice_nonneg ..))
  · simpa using (replicationPrice_bound (k := 1) (R := R) (δ := δ) (E := E)
      (U := D) (K := K) u t)
  rw [neg_mul,neg_le_neg_iff,replicationRate,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_left (mul_nonneg (lt_min h.rate h.crossRate).le (Nat.cast_nonneg _))
    (by positivity) (pow_le_pow_right₀ (by norm_num) t)

end RootBounds

end KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
