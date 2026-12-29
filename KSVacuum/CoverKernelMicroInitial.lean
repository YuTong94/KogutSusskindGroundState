import KSVacuum.CoverKernelMicroRelative
import KSVacuum.CoverKernelMicroScalar
import KSVacuum.VarianceSymmetrySeries
import KSVacuum.RegularUpperInitial

/-!
# From rooted microscopic Taylor errors to the initial logarithmic estimate
-/

noncomputable section
open Filter Topology Finset Real MeasureTheory
open scoped ContDiff Classical Quaternion ENNReal
namespace KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice

open Physical Physical.PW.Micro

open Atlas Linearized TreeChart TreeChart.Series
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms

variable {N M T : ℕ} [NeZero N] [NeZero M] [NeZero T]
  {r c a R S C H ρ : ℝ}
variable {k : ℕ} {g f : AxisMap k} {D : Responses g f c}
  {G : Entries} {u : ℕ → ℝ} {K : ℝ}

def RootError (r a : ℝ) (D : Responses g f c) (G : Entries) (u : ℕ → ℝ)
    (K : ℝ) (U : Edge N M T → GroupQ) : Prop :=
  ∀ x, |expansionAt r c a U x - (correctionScalar u a + rootSeries D G a (root x) U)| ≤
    K*a^4

theorem RootError.total {U : Edge N M T → GroupQ} (h : RootError r a D G u K U) :
    |(heatScalar a c * (Fintype.card (Vert N M T):ℝ) - ∑ x, expansionAt r c a U x) -
      (initialScalar u a c * Fintype.card (Vert N M T) - Series.action D G a U)| ≤
        K * Fintype.card (Vert N M T) * a^4 := by
  have p := (abs_sum_le_sum_abs _ _).trans
    (sum_le_sum (s := univ) (fun x _ => h x))
  rw [sum_sub_distrib,sum_add_distrib,rootSeries_sum,sum_const,sum_const,
    card_univ,nsmul_eq_mul,nsmul_eq_mul] at p
  rw [initialScalar]
  refine le_trans (le_of_eq ?_) (le_trans p (le_of_eq (by ring)))
  rw [← abs_neg]
  congr 1
  ring

variable {X Y : ℕ} [NeZero X] [NeZero Y] {B β : ℝ} {V : GridLevel X Y c B β}

theorem Relative.initial (h : Relative r c a R H) (w : MicroEuler.Slab r S c)
    (k : threshold ρ a ≤ R/64) (q : threshold ρ a < S)
    (t : ∀ U ∈ V.good ρ a, RootError r a V.D G u K U) :
    V.InitialEstimate ρ a G (initialScalar u a c * V.sites) (2*H+K)
      (density (kernelLimit a c spatialPotential)) := by
  intro U e
  obtain ⟨f,b,d⟩ := h.product (show Round U (threshold ρ a) from e) k
  rw [expansion_sum w (show Round U (threshold ρ a) from e) q] at d
  refine ⟨f,b,((abs_sub_le _ _ _).trans (add_le_add d (t U e).total)).trans_eq ?_⟩
  rw [GridLevel.sites]
  ring

end KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
