import KSVacuum.EllipticSplitSample

/-!
# The attained minimum over all child paths for prescribed total temporal angle
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open MeasureTheory Filter LinearMap
open scoped InnerProductSpace ComplexConjugate
variable {k N r l : ℕ} [NeZero N] {Q U : Slice N} {c t R : ℝ} {i : Fin 3}
variable {p : ℕ} {Z : Finset (Site N)}

namespace SplitTime
variable (w : Level k r (p:ℝ)⁻¹)

variable (c : ℝ) (Q U : Slice N) (b : ℕ → Nodes N)

omit [NeZero N] in
theorem fill_same (X : Fields N) (u : Nodes N) : Vanishes ((fill X u).field - X) := by
  rw [Vanishes,map_sub,map_sub,fill_space X u (by decide : (0:Fin 3) ≠ 2),
    fill_space X u (by decide : (1:Fin 3) ≠ 2),sub_self,sub_self]
  exact ⟨rfl,rfl⟩

theorem sample_start : Vanishes ((sample w c Q U b 0).field - Q.field) := by
  have a : (part w c Q U 0).X 0 = Q.field := by
    rw [Segment.X,Segment.time_zero,part,zero,path_zero]
  rw [sample,a,show offset Q b 0 = 0 by simp [offset],map_zero,sub_zero]
  exact fill_same _ _

theorem sample_end (hb : ∑ j ∈ range p, b j = p • component 2 N Q.field) :
    Vanishes ((sample w c Q U b p).field - U.field) := by
  have a : (part w c Q U p).X 0 = U.field := by
    rw [Segment.X,Segment.time_zero,part,last w,path_one]
  have d : offset Q b p = 0 := by
    simp only [offset,sum_sub_distrib,sum_const,card_range,hb,sub_self]
  rw [sample,a,d,map_zero,sub_zero]
  exact fill_same _ _

theorem recover_joins (hb : ∑ j ∈ range p, b j = p • component 2 N Q.field) :
    (recover w c Q U b).Joins p Q U where
  first := sample_start w c Q U b
  last := sample_end w c Q U b hb
  total := by simp only [recover,sample_time,hb]

include w in
theorem minimum (hc : 0 < c) (hb : ∑ j ∈ range p, b j = p • component 2 N Q.field) :
    (∃ A : Pieces r c N, A.Joins p Q U ∧ (∀ j, component 2 N (A.plane j).field = b j) ∧
      A.value p = (p:ℝ)⁻¹ * cellEnergy k c univ Q U) ∧
    ∀ A : Pieces r c N, A.Joins p Q U →
      (p:ℝ)⁻¹ * cellEnergy k c univ Q U ≤ A.value p ∧
      (A.value p = (p:ℝ)⁻¹ * cellEnergy k c univ Q U →
        ∀ Z : Finset (Site N), cellEnergy k c Z Q U = p * A.localValue p Z) := by
  refine ⟨⟨recover w c Q U b,recover_joins w c Q U b hb,sample_time w c Q U b,
    recover_value w c Q U b⟩,fun A h => ⟨A.lower w hc h,fun he Z => ?_⟩⟩
  rw [A.local_minimum w hc h he,← mul_assoc,mul_inv_cancel₀
    (by exact_mod_cast (count w).ne'),one_mul]

end SplitTime

end KSVacuum.Uneven.Slab.Elliptic
