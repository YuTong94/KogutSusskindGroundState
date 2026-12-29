import KSVacuum.VarianceSymmetryTerms
import KSVacuum.VarianceSymmetryTree

/-!
# Passing coefficient bounds and colour invariance to cover limits
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas TreeChart TreeChart.Series
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow
variable {I : Type} {u : Filter I} {j d : ℕ} {α C : ℝ}
  {F : I → Coefficient d} {H : Coefficient d} {G : I → Entries} {A : Entries}


/-- The assigned quadratic term and orders omitted from the action are
excluded. No convergence of the unrestricted scalar is requested. -/
def EntryLimit (u : Filter I) (G : I → Entries) (A : Entries) : Prop :=
  ∀ j d, Local.Listed j d → (j,d) ≠ (0,2) →
    ∀ v q, Tendsto (fun i => G i j d v q) u (𝓝 (A j d v q))

def SlotSymmetry (A : Entries) : Prop :=
  ∀ j d, Local.Listed j d → (j,d) ≠ (0,2) →
    ∀ v q (σ : Equiv.Perm (Fin d)), A j d v (q ∘ σ) = A j d v q

theorem controlled_finset (h : Controlled H α C) (v : Energy.Lattice) (s : Finset (Slots d)) :
    ∑ q ∈ s, weight α v q * |H v q| ≤ C :=
  ((h v).1.sum_le_tsum _ (fun _ _ => mul_nonneg (exp_pos _).le (abs_nonneg _))).trans (h v).2

theorem controlled_of_finset
    (h : ∀ v (s : Finset (Slots d)), ∑ q ∈ s, weight α v q * |H v q| ≤ C) :
    Controlled H α C := by
  intro v
  have t (q : Slots d) : 0 ≤ weight α v q * |H v q| := mul_nonneg (exp_pos _).le (abs_nonneg _)
  exact ⟨summable_of_sum_le t (h v),Real.tsum_le_of_sum_le t (h v)⟩

theorem colourSum_limit (h : ∀ v q, Tendsto (fun i => F i v q) u (𝓝 (H v q)))
    (v : Energy.Lattice) (e : Fin d → Index) (X : Fin d → Color) :
    Tendsto (fun i => colourSum (F i) v e X) u (𝓝 (colourSum H v e X)) :=
  tendsto_finsetSum _ (fun a _ => (h v (merge d (e,a))).mul_const _)

variable [u.NeBot]

theorem controlled_limit (a : ∀ᶠ i in u, Controlled (F i) α C)
    (h : ∀ v q, Tendsto (fun i => F i v q) u (𝓝 (H v q))) : Controlled H α C := by
  apply controlled_of_finset
  intro v s
  exact le_of_tendsto (tendsto_finsetSum s (fun q _ => (h v q).abs.const_mul _))
    (a.mono fun _ b => controlled_finset b v s)

theorem isotropic_limit (a : ∀ᶠ i in u, Isotropic (F i))
    (h : ∀ v q, Tendsto (fun i => F i v q) u (𝓝 (H v q))) : Isotropic H := by
  intro v e X g
  exact tendsto_nhds_unique_of_eventuallyEq (colourSum_limit h v e _) (colourSum_limit h v e X)
    (a.mono fun _ b => b v e X g)

variable (h : EntryLimit u G A)
include h

theorem EntryLimit.admissible (a : ∀ᶠ i in u, Series.Admissible (G i) α C) :
    Series.Admissible A α C :=
  fun j d l b => controlled_limit (a.mono fun _ t => t j d l b) (h j d l b)

theorem EntryLimit.classical (a : ∀ᶠ i in u, ClassicalSymmetry (G i)) : ClassicalSymmetry A := by
  intro d hd
  obtain ⟨x,y⟩ := mem_Icc.mp hd
  exact isotropic_limit (a.mono fun _ t => t d hd)
    (h 0 d (by unfold Local.Listed; omega) (by simp; omega))

theorem EntryLimit.lower (a : ∀ᶠ i in u, LowerSymmetry (G i)) : LowerSymmetry A := by
  intro j hj d hd
  obtain ⟨x,y⟩ := mem_Icc.mp hj
  obtain ⟨x',y'⟩ := mem_Icc.mp hd
  exact isotropic_limit (a.mono fun _ t => t j hj d hd)
    (h j d (by unfold Local.Listed; omega) (by simp; omega))

theorem EntryLimit.slots (a : ∀ᶠ i in u, SlotSymmetry (G i)) : SlotSymmetry A := by
  intro j d l b v q σ
  exact tendsto_nhds_unique_of_eventuallyEq (h j d l b v (q ∘ σ)) (h j d l b v q)
    (a.mono fun _ t => t j d l b v q σ)

end KSVacuum.Haar.Forest.Rect.Mesh
