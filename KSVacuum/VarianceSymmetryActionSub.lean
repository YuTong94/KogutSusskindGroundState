import KSVacuum.VarianceSymmetryPassage

/-!
# Cancellation of a common assigned quadratic term under tensor changes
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

variable {n m l : ℕ} (v : Energy.Lattice) (V : Edge n m l → GroupQ)

variable [NeZero n] [NeZero m] [NeZero l] {B : Entries} {L M : Coefficient d}
  {r : ℕ} {g f : Uneven.AxisMap r} {c : ℝ} (D : Responses g f c) (z : ℝ)
  (p : 0 < α) (a : Series.Admissible A α C) (b : Series.Admissible B α C)


omit [NeZero n] [NeZero m] [NeZero l] in
include p in
theorem evaluate_sub (h : Controlled L α C) (k : Controlled M α C) :
    evaluate L v V - evaluate M v V = evaluate (L-M) v V := by
  rw [evaluate,evaluate,evaluate,← (h.absolute v p V).of_norm.tsum_sub (k.absolute v p V).of_norm]
  apply tsum_congr
  intro q
  simp only [Series.contribution,Pi.sub_apply,sub_mul]

include p a b

theorem term_sub (h : Local.Listed j d) (k : (j,d) ≠ (0,2)) :
    Series.term (A j d) V - Series.term (B j d) V = Series.term ((A-B) j d) V := by
  rw [Series.term,Series.term,Series.term,← sum_sub_distrib]
  exact sum_congr rfl (fun x _ => evaluate_sub (root x) V p (a j d h k) (b j d h k))

theorem higher_sub :
    higher A V - higher B V = higher (A-B) V := by
  rw [higher,higher,higher,← sum_sub_distrib]
  apply sum_congr rfl
  intro d h
  obtain ⟨x,y⟩ := mem_Icc.mp h
  exact term_sub V p a b (by unfold Local.Listed; omega) (by simp; omega)

theorem corrections_sub :
    corrections A z V - corrections B z V = corrections (A-B) z V := by
  rw [corrections,corrections,corrections,← sum_sub_distrib]
  apply sum_congr rfl
  intro j h
  obtain ⟨x,y⟩ := mem_Icc.mp h
  rw [← mul_sub,← sum_sub_distrib]
  apply congrArg
  apply sum_congr rfl
  intro d hd
  obtain ⟨x',y'⟩ := mem_Icc.mp hd
  exact term_sub V p a b (by unfold Local.Listed; omega) (by simp; omega)

theorem action_sub :
    Series.action D A z V - Series.action D B z V =
      z⁻¹ * higher (A-B) V + corrections (A-B) z V := by
  rw [Series.action,Series.action,add_sub_add_comm,← mul_sub,classicalEnergy,classicalEnergy,
    add_sub_add_left_eq_sub,one_mul,one_mul,higher_sub V p a b,corrections_sub V z p a b]

end KSVacuum.Haar.Forest.Rect.Mesh
