import KSVacuum.VarianceSymmetryParityTerms
import KSVacuum.VarianceSymmetryParityPair

/-!
# Two parity actions, their average and the time invariance of the input
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas TreeChart TreeChart.Series
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow
variable {d n m l : ℕ} {F : Coefficient d} {G : Entries} {α C : ℝ}

variable (V : Edge n m l → GroupQ)

theorem layerTiling (n m l : ℕ) : ParentTiling n m 1 n m l := ⟨dvd_refl _,dvd_refl _,one_dvd _⟩

theorem layer_kernel (k : ℕ) :
    (layerTiling n m l).vertex (layerStep k) = 0 :=
  Prod.ext (map_zero _) (Prod.ext (map_zero _) (Subsingleton.elim _ _))

variable [NeZero n] [NeZero m] [NeZero l] {k X Y : ℕ}
  {g f : Uneven.AxisMap k} {c B β : ℝ} {D : Responses g f c}
  (q₁ : g.Repeats n X) (q₂ : f.Repeats m Y)
  (grid : CompleteGrid g f c B β) (hc : 0 < c)
  (h : Series.Admissible G α C) (p : 0 < α) (a : RepeatingOutputs n m l G)

include h p a in
theorem parity_higher :
    higher (parityMean G) V = (higher G V + higher G (nextLayer 1 V))/2 := by
  unfold higher
  rw [← sum_add_distrib,sum_div]
  refine sum_congr rfl fun r hr => ?_
  obtain ⟨x,y⟩ := mem_Icc.mp hr
  exact parity_term V (h 0 r (by unfold Local.Listed; omega) (by simp; omega)) p
    (a 0 (by norm_num) r)

include h p a in
theorem parity_corrections (z : ℝ) :
    corrections (parityMean G) z V =
      (corrections G z V + corrections G z (nextLayer 1 V))/2 := by
  unfold corrections
  rw [← sum_add_distrib,sum_div]
  refine sum_congr rfl fun j hj => ?_
  rw [← mul_add,mul_div_assoc,← sum_add_distrib,sum_div]
  refine congrArg (_ * ·) (sum_congr rfl fun r hr => ?_)
  obtain ⟨x,y⟩ := mem_Icc.mp hj
  obtain ⟨u,v⟩ := mem_Icc.mp hr
  exact parity_term V (h j r (by unfold Local.Listed; omega) (by simp; omega)) p (a j y r)

include q₁ q₂ grid hc

include h p a in
theorem parity_action (D : Responses g f c) (z : ℝ) :
    Series.action D (parityMean G) z V =
      (Series.action D G z V + Series.action D G z (nextLayer 1 V))/2 := by
  have i : classicalPart D (nextLayer 1 V) = classicalPart D V :=
    (layerTiling n m l).classicalPart_shift V q₁ q₂ grid hc _ (layer_kernel 1)
  unfold Series.action classicalEnergy
  rw [parity_higher V h p a,parity_corrections V h p a,i]
  ring

theorem activity_next (g₀ : RepeatingClassical n m 1 G) (g₁ : RepeatingLower n m 1 G)
    (D : Responses g f c) (z : ℝ) (r : ℕ) :
    activity D G z (nextLayer r V) = activity D G z V := by
  have i : classicalEnergy D G 1 (nextLayer r V) = classicalEnergy D G 1 V :=
    (layerTiling n m l).classicalEnergy_shift q₁ q₂ grid hc g₀ 1 V _ (layer_kernel r)
  have j : corrections G z (nextLayer r V) = corrections G z V :=
    sum_congr rfl fun b hb => congrArg (_ * ·) (sum_congr rfl fun d hd =>
      (layerTiling n m l).term_shift V _ (layer_kernel r) (g₁ b hb d hd))
  rw [activity,activity,Series.action,Series.action,i,j]

end KSVacuum.Haar.Forest.Rect.Mesh
