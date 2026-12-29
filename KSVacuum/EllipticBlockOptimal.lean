import KSVacuum.EllipticBlockExpand

/-!
# Expansion attains the lower bound, including the time seam
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open MeasureTheory Filter LinearMap
open scoped InnerProductSpace ComplexConjugate
variable {k r p m l N T : ℕ} [NeZero T] [NeZero p] [NeZero N] [NeZero m] [NeZero l]
  {c B : ℝ} {t : Fin T} {j : ℕ} {i : Fin 3}
  {g f : AxisMap k} {u v : AxisMap r} {a b : AxisMap p}
  {Q U : Slice N}
namespace Blocking
open SplitTime

variable (w : Level k r (p:ℝ)⁻¹) (c : ℝ) (W : Fin T → Slice N)

theorem expand_end (t : Fin T) (hj : j ≤ p) :
    Vanishes ((plane (expand w c W) t j).field - ((chain w c W t).plane j).field) := by
  rcases hj.eq_or_lt with e₀|h
  · subst j
    have a (i : Fin 3) (hi : i ≠ 2) : component i N (plane (expand w c W) t p).field =
        component i N ((chain w c W t).plane p).field := by
      have e : plane (expand w c W) t p = plane (expand w c W) (t+1) 0 := by
        rw [plane,address_last,plane]
      rw [e,expand_space w c W (t+1) hi,Pieces.trace_of_vanishes
        (chain_joins w c W t).last hi,neg_add,sub_eq_add_neg]
    rw [Vanishes,map_sub,map_sub,a _ (by decide : (0:Fin 3) ≠ 2),
      a _ (by decide : (1:Fin 3) ≠ 2),sub_self,sub_self]
    exact ⟨rfl,rfl⟩
  rw [expand_at w c W t h,sub_self]
  exact vanishes_zero

theorem expand_piece (hc : 0 < c) (t : Fin T) (hj : j < p) :
    ((pieces r c (expand w c W) t).path j).value ≤ ((chain w c W t).path j).value := by
  rw [pieces,Trial.interp_value,local_congr (congrArg Slice.field (expand_at w c W t hj))
    (expand_end w c W t hj)]
  exact Trial.lower _ hc

theorem expand_energy (hc : 0 < c) :
    energy r c (expand w c W) = (p:ℝ)⁻¹ * energy k c W := by
  apply le_antisymm
  · rw [← sum_pieces,energy,← Equiv.sum_comp (Equiv.neg _)
      (fun d => cellEnergy k c univ (W d) (W (d-1))),Finset.mul_sum]
    apply sum_le_sum
    intro t _
    change _ ≤ (p:ℝ)⁻¹ * cellEnergy k c univ (W (-t)) (W (-t-1))
    rw [← chain_value w c W t]
    exact sum_le_sum fun j hj => expand_piece w c W hc t (mem_range.mp hj)
  have b := lower (expand w c W) w hc
  rwa [energy_congr (compress_expand w c W)] at b

omit [NeZero m] in
theorem expand_reads (g f : AxisMap k) (m : ℕ) :
    reads g f m (compress p (expand w c W)) = reads g f m W := by
  funext t
  rw [reads,reads,compress_expand]

end Blocking

end KSVacuum.Uneven.Slab.Elliptic
