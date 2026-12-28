import KSVacuum.EllipticCellGram

/-!
# Bounding polarized cell integrals by two local curvature estimates
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open scoped InnerProductSpace ComplexConjugate
open LinearMap
variable {k N : ℕ} [NeZero N] {q z : Triple} {c p t τ : ℝ} {D : ℂ}
variable {P Q U V : Slice N} {i : Fin 3}
variable {Q' U' : Slice N}
open MeasureTheory
variable {Z : Finset (Site N)}
variable {H H' B : ℝ}

structure Curvature (k : ℕ) (c : ℝ) (Z : Finset (Site N)) (Q U : Slice N) (H : ℝ) : Prop where
  mag : ∀ t ∈ Set.Icc (0:ℝ) 1, ‖cut Z (magnetic k c t Q U)‖ ≤ H
  elec : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ a, a ≠ 2 → ‖cut Z (slabVelocity k c t a Q U)‖ ≤ H

theorem Curvature.nonneg (h : Curvature k c Z Q U H) : 0 ≤ H :=
  (norm_nonneg _).trans (h.mag 0 ⟨le_rfl,zero_le_one⟩)

theorem Curvature.mono (h : Curvature k c Z Q U H) (l : H ≤ H') :
    Curvature k c Z Q U H' :=
  ⟨fun t ht => (h.mag t ht).trans l,fun t ht a w => (h.elec t ht a w).trans l⟩

theorem restricted_bound {u v : Nodes N} (g : ‖cut Z u‖ ≤ H') (h : ‖cut Z v‖ ≤ H) :
    ‖restrictedPair Z u v‖ ≤ H'*H :=
  (norm_inner_le_norm ..).trans (mul_le_mul g h (norm_nonneg _) ((norm_nonneg _).trans g))

theorem cellDensity_bound (hc : 0 < c) (l : scale c ≤ B)
    (g : Curvature k c Z Q' U' H') (h : Curvature k c Z Q U H)
    (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ‖cellDensity k c t Z Q' U' Q U‖ ≤ B*(H'*H) := by
  have q := mul_nonneg g.nonneg h.nonneg
  rw [cellDensity]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,norm_inv,Complex.norm_real,norm_of_nonneg hc.le]
  have v := (norm_add_le _ _).trans (add_le_add
    (restricted_bound (g.elec t ht 0 (by decide)) (h.elec t ht 0 (by decide)))
    (restricted_bound (g.elec t ht 1 (by decide)) (h.elec t ht 1 (by decide))))
  apply (add_le_add (mul_le_mul_of_nonneg_left v (inv_nonneg.mpr hc.le))
    (mul_le_mul_of_nonneg_left (restricted_bound (g.mag t ht) (h.mag t ht)) hc.le)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right l q)
  unfold scale
  rw [div_eq_mul_inv]
  linarith [mul_nonneg (inv_nonneg.mpr hc.le) q]

theorem cellPair_bound (hc : 0 < c) (l : scale c ≤ B)
    (g : Curvature k c Z Q' U' H') (h : Curvature k c Z Q U H) :
    ‖cellPair k c Z Q' U' Q U‖ ≤ B/2 * (H'*H) := by
  have b (t : ℝ) (ht : t ∈ Set.uIoc (0:ℝ) 1) :=
    cellDensity_bound hc l g h t (by
      rw [Set.uIoc_of_le zero_le_one] at ht
      exact ⟨ht.1.le,ht.2⟩)
  rw [cellPair,norm_mul]
  apply (mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_of_norm_le_const b)
    (norm_nonneg _)).trans_eq
  norm_num
  ring

theorem cut_mono {Z' : Finset (Site N)} (l : Z ⊆ Z') (v : Nodes N) :
    ‖cut Z v‖ ≤ ‖cut Z' v‖ := by
  rw [cut_norm,cut_norm,window,window]
  exact sqrt_le_sqrt (sum_le_sum_of_subset_of_nonneg l fun _ _ _ => sq_nonneg _)

end KSVacuum.Uneven.Slab.Elliptic
