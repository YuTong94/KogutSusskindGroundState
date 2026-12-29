import KSVacuum.CoverKernelCompactSecond
import KSVacuum.CompactSliceReduction

/-!
# Uniform compact boxes and normalized gaps from the band estimates
-/

noncomputable section
open Finset Real MeasureTheory
open scoped Classical ENNReal
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas Linearized TreeChart TreeChart.Series
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms

open Physical FixedStop
namespace MicroSlice.Parameters

variable {m N J : ℕ} {c x₀ X x ρ D d : ℝ} {p : Parameters m c}
  {s : p.Cutoffs x₀ X J ρ} (hm : 1 < m)

/-- The bound is uniform in the lattice size. Both cost constants are fixed before
the small terminal spacing, and before either history is chosen. -/
def UniformBands (p : Parameters m c) : Prop :=
  ∀ x₀, 0 < x₀ → ∀ X : ℝ, Weak.small fun ρ =>
    ∀ r : ρ ≤ 1, ∃ (J : ℕ) (D d : ℝ), 200 ≤ J ∧ 0 ≤ D ∧ 0 < d ∧
    Weak.small fun z => ∀ s : p.Cutoffs x₀ X J ρ, s.z = z →
      400*z ≤ ρ * floorLength x₀ c ^ 2 →
      ∀ {N : ℕ} [NeZero N] {x : ℝ} (a : s.Sample N x), 2 ≤ N →
      ∀ {G : Entries} {S : ℝ} (g : a.Starts G S), a.BandProof g r D d

namespace UniformBands
variable (h : p.UniformBands)
include h

theorem comparison (hx : 0 < x₀) (X : ℝ) :
    ∃ (J : ℕ) (ρ D d : ℝ) (s : p.Cutoffs x₀ X J ρ) (u : 0 ≤ D) (v : 0 < d),
      s.Uniform hm (s.costs u v) := by
  obtain ⟨t,ht,_,b⟩ := h x₀ hx X
  let ρ := min t (strict CoarseFrame.constant)
  have hp : 0 < ρ := lt_min ht (strict_pos _)
  have tight : ρ ≤ strict CoarseFrame.constant := min_le_right _ _
  have r := tight.trans (strict_le _)
  obtain ⟨J,D,d,e,u,v,q⟩ := b ρ hp (min_le_left _ _) r
  obtain ⟨s,f,bands⟩ := p.framed (X := X) hx e hp q
  refine ⟨J,ρ,D,d,s,u,v,?_⟩
  intro N _ x a hN
  obtain ⟨G,S,g⟩ := a.starts
  exact a.second g hN hm u v r tight f (bands s rfl f a hN g)

theorem compact (hx : 0 < x₀) (X : ℝ) : Nonempty (BareCompact hm x₀ X) := by
  obtain ⟨_,_,_,_,s,u,v,w⟩ := h.comparison hm hx X
  exact Cutoffs.compact hm u v s w

theorem gap_normalized (hx : 0 < x₀) (X : ℝ) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ {N : ℕ} (n : Size N) {x u : ℝ}, x ∈ Set.Icc x₀ X →
      u ∈ Set.Icc (0:ℝ) 1 → γ ≤ gap n.pos hm x u / x := by
  obtain ⟨_,_,_,_,s,u,v,w⟩ := h.comparison hm hx X
  exact Cutoffs.gap_normalized hm u v s w

end UniformBands

end MicroSlice.Parameters

end KSVacuum.Haar.Forest.Rect.Mesh
