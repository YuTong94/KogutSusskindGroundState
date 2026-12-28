import KSVacuum.NeumannPins

/-!
# Coordinate variational inequalities on a closed rectangle
-/

noncomputable section
open MeasureTheory Set Finset Real
namespace KSVacuum.Neumann

variable {I : Type} [DecidableEq I] [Fintype I]

open Filter Topology
variable {B : Box I} {P : Potential I} {m x : I → ℝ}

omit [DecidableEq I] [Fintype I] in
theorem Box.min_exists (B : Box I) (f : Fn I) : ∃ x ∈ B.carrier, IsMinOn f B.carrier x :=
  isCompact_Icc.exists_isMinOn ⟨_,B.nonempty⟩ f.continuous.continuousOn

omit [Fintype I] in
theorem Box.mem_update (hx : x ∈ B.carrier) {i : I} {t : ℝ} (ht : t ∈ Icc (B.lo i) (B.hi i)) :
    Function.update x i t ∈ B.carrier := by
  constructor <;> intro j <;> by_cases h : j = i
  · subst j; rw [Function.update_self]; exact ht.1
  · rw [Function.update_of_ne h]; exact hx.1 j
  · subst j; rw [Function.update_self]; exact ht.2
  · rw [Function.update_of_ne h]; exact hx.2 j

omit [Fintype I] in
theorem variational (hx : x ∈ B.carrier) (e : IsMinOn P.U B.carrier x)
    (i : I) (v : ℝ) (hv : v ∈ Icc (B.lo i) (B.hi i)) :
    (x i-v) * P.A i x ≤ 0 := by
  let f := fun t : ℝ => P.U (Function.update x i (x i + t * (v - x i)))
  have d : HasDerivAt f (P.A i x * (v - x i)) 0 := by
    have a := ((hasDerivAt_id' (0 : ℝ)).mul_const (v - x i)).const_add (x i)
    rw [one_mul] at a
    have b : HasDerivAt (fun s => P.U (Function.update x i s)) (P.A i x)
        (x i + 0 * (v - x i)) := by simpa using (P.dU i).at_point x
    exact b.comp (h := fun t : ℝ => x i + t * (v - x i)) 0 a
  have z : 0 ≤ P.A i x * (v - x i) := by
    apply ge_of_tendsto d.tendsto_slope_zero_right
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Iic_mem_nhds (by norm_num : (0:ℝ) < 1))] with t hp ht
    rw [zero_add, smul_eq_mul]
    apply mul_nonneg (inv_nonneg.mpr (show 0 < t from hp).le)
    have b : x i + t * (v - x i) ∈ Icc (B.lo i) (B.hi i) :=
      (convex_Icc _ _).add_smul_sub_mem ⟨hx.1 i,hx.2 i⟩ hv ⟨(show 0 < t from hp).le,ht⟩
    apply sub_nonneg.mpr
    have q : f 0 = P.U x := by simp [f]
    rw [q]
    exact e (Box.mem_update hx b)
  linarith

omit [Fintype I] in
theorem stationary (hx : x ∈ B.carrier) (e : IsMinOn P.U B.carrier x)
    (hi : ∀ i, B.lo i < x i ∧ x i < B.hi i) (i : I) : P.A i x = 0 := by
  have a := variational hx e i (B.lo i) (left_mem_Icc.mpr (B.lt i).le)
  have b := variational hx e i (B.hi i) (right_mem_Icc.mpr (B.lt i).le)
  exact le_antisymm
    (nonpos_of_mul_nonpos_right a (sub_pos.mpr (hi i).1))
    (nonneg_of_mul_nonpos_right b (sub_neg.mpr (hi i).2))

end KSVacuum.Neumann
