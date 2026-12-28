import KSVacuum.CircleSplit

/-!
# Partial sums and the volume of time blocking

The input root slot stores the constant time translation on step i.
The output root slot stores the partial sum ending at i, including i.
A nonroot slot stores the based potential before and the full potential after.
-/

noncomputable section
open MeasureTheory Finset
namespace KSVacuum.QuotientVolume

variable {N n m T d : ℕ}
open Haar Axis KSVacuum.QuotientVolume.Circle
namespace Interval
variable (hn : 0 < N)

abbrev P (N d : ℕ) := GaugeIndex N d → ℝ

def accum (u : P N d) (i : ℕ) (a : Fin 3) :=
  ∑ j : Fin d, if j.val < i then u (j,root hn,a) else 0

@[simp] theorem start (u : P N d) (a : Fin 3) : accum hn u 0 a = 0 := by simp [accum]

theorem total (u : P N d) (a : Fin 3) :
    accum hn u d a = ∑ j : Fin d, u (j,root hn,a) := by simp [accum]

theorem shift (u : P N d) (i : Fin d) (a : Fin 3) :
    accum hn u (i.val+1) a = u (i,root hn,a) + accum hn u i.val a := by
  rw [← sub_eq_iff_eq_add,accum,accum,← sum_sub_distrib,sum_eq_single i]
  · simp
  · intro j _ h
    have : j.val ≠ i.val := fun e => h (Fin.ext e)
    by_cases q : j.val < i.val
    · simp [q,show j.val < i.val+1 by omega]
    simp [q,show ¬j.val < i.val+1 by omega]
  simp

def rearrange (hn : 0 < N) (d : ℕ) : P N d →ₗ[ℝ] P N d where
  toFun u s := u s + accum hn u s.1.val s.2.2
  map_add' x y := by
    funext s
    simp only [Pi.add_apply,accum]
    simp_rw [ite_add_zero,sum_add_distrib]
    ring
  map_smul' r x := by
    funext s
    simp [accum,mul_add,mul_sum,mul_ite]

theorem unipotent (d : ℕ) : (rearrange hn d).det = 1 := by
  have q : Ranked (rearrange hn d) (fun s => s.1.val) (fun _ => 1) := by
    intro s x h
    change x s + accum hn x s.1.val s.2.2 = 1 * x s
    have : accum hn x s.1.val s.2.2 = 0 := by
      refine sum_eq_zero ?_
      intro j _
      split
      · exact h (j,root hn,s.2.2) ‹_›
      rfl
    rw [this,add_zero,one_mul]
  simp [q.det]

theorem blocks {I : Type} [Fintype I] (d : I → ℕ) :
    MeasurePreserving (fun (u : (i : I) → P N (d i)) i => rearrange hn (d i) (u i))
      volume volume :=
  measurePreserving_pi (fun _ => volume) (fun _ => volume) (fun i => preserving (unipotent hn (d i)))

end Interval
end KSVacuum.QuotientVolume
