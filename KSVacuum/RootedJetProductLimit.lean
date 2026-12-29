import KSVacuum.RootedJetRowTail

/-!
# Limits of products of two varying rectangular circulation matrices
-/

noncomputable section
open Filter Topology MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace ENNReal
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas TreeChart TreeChart.Series Linearized Real Finset
open Uneven.Slab.Elliptic.Exhaustion hiding origin project
open Energy.Flow Hessian.Cover
variable {α C p q : ℝ} {x y v : Energy.Lattice}
  {L Z : Series.Slot → Series.Slot → ℝ}
  (h : 0 < α) (u : 0 ≤ C) (b : 2 ≤ p) (c : 2 ≤ q)
  (a : SlotRows C α p x y L) (d : SlotRows C α q y v Z)
  (i j : Series.Slot) (R : ℕ)
variable {F G : ℕ → Series.Slot → Series.Slot → ℝ}
  (s : ∀ j, SlotRows C α p x y (F j))
  (t : ∀ j, SlotRows C α q y v (G j))
  (l : ∀ z, Tendsto (fun r => F r i z) atTop (𝓝 (L i z)))
  (l' : ∀ z, Tendsto (fun r => G r z j) atTop (𝓝 (Z z j)))

include h u c a d s t l l'

theorem product_limit :
    Tendsto (fun r => rowCompose (F r) (G r) i j) atTop (𝓝 (rowCompose L Z i j)) := by
  rw [Metric.tendsto_nhds]
  intro ε e
  obtain ⟨R,hR⟩ := buffer_exists (half_pos h) e (productMass p q α C x i)
  have z := tendsto_finsetSum (markedBox y R) (fun a _ => (l a).mul (l' a))
  filter_upwards [Metric.tendsto_nhds.mp z _ (half_pos e)] with r hr
  rw [Real.dist_eq] at hr ⊢
  have e₀ := product_tail h u c (s r) (t r) i j R
  have e₁ := product_tail h u c a d i j R
  let A := ∑ z ∈ markedBox y R, F r i z * G r z j
  let B := ∑ z ∈ markedBox y R, L i z * Z z j
  apply (abs_sub_le _ A _).trans_lt
  apply (add_le_add e₀ (abs_sub_le A B _)).trans_lt
  rw [abs_sub_comm B]
  change |A - B| < ε/2 at hr
  linarith only [hr,e₁,hR]

end KSVacuum.Haar.Forest.Rect.Mesh
