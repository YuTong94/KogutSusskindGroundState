import KSVacuum.SlabSplitting

/-!
# Absorption of the interpolation error on transverse modes
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab

variable {x y p c t : ℝ}
open scoped ComplexConjugate

variable {k m N : ℕ} [NeZero m] [NeZero N] {g f : AxisMap k}
    (h : g.Regular m N) (p' : f.Regular m N)

theorem volume_add (U V : Channels N) :
    volume (U+V) ≤ 2*volume U + 2*volume V := by
  simp only [volume,weight,mul_sum,← sum_add_distrib,Pi.add_apply]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun a _ => ?_
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans (AxisMap.twice_sum _ _)

theorem volume_neg (V : Channels N) : volume (-V) = volume V := by
  simp [volume,weight]

theorem volume_sub (U V : Channels N) :
    volume (U-V) ≤ 2*volume U + 2*volume V := by
  rw [sub_eq_add_neg]
  exact (volume_add _ _).trans_eq (by rw [volume_neg])

include h p'

theorem absorption (T U V : Channels N) (a : T = U+V) (b : volume U ≤ volume T)
    (q : volume T ≤ volume (T - smooth g f m N T)) :
    volume T ≤ 15000 * (variation k U + volume V) := by
  let S := smooth g f m N
  have u : volume (U-S U) ≤ 7000*variation k U + volume U/100 := by
    rw [← volume_neg,neg_sub]
    exact smooth_bound_diff h p' U
  have v : volume (V-S V) ≤ 290*volume V := by
    have t := volume_sub V (S V)
    have z : volume (S V) ≤ 144*volume V := smooth_bound h p' V
    linarith only [t,z]
  have w : volume T ≤ volume ((U-S U) + (V-S V)) := q.trans_eq (by
    change volume (T-S T) = _
    rw [a,map_add]
    congr 1
    abel)
  linarith only [b,w.trans (volume_add _ _),u,v,volume_nonneg V,variation_nonneg (k := k) U]

theorem transverse_control (hc : 0 < c) (ht : t ∈ Set.Icc (-1:ℝ) 1) (D : ℂ)
    (Y : Channels N) (a : readout g f N m Y = 0) :
    ∃ (v : CPlane N) (T : Channels N), Y = T + gradient k D v ∧
      volume T ≤ 30000 * scale c * volume (factor k D c t N Y) := by
  obtain ⟨v,T,U,V,r,s,b,q,w⟩ := splitting hc ht k D Y
  have d : smooth g f m N Y = 0 := by rw [smooth,LinearMap.comp_apply,a,map_zero]
  rw [r,map_add,smooth_gradient h p'] at d
  have j : volume T ≤ volume (T - smooth g f m N T) := by
    rw [sub_eq_add_neg,← eq_neg_of_add_eq_zero_right d]
    apply q
  refine ⟨v,T,r,?_⟩
  linarith only [absorption h p' T U V s b j,w]

end KSVacuum.Uneven.Slab
