import KSVacuum.EighthDegree

/-!
# One pairing step and the derivative insertion at the stopping threshold
-/

noncomputable section
open Finset Real MeasureTheory
namespace KSVacuum.Perturbed

variable {I : Type} [Fintype I] [DecidableEq I]
variable {z L R a : ℝ} {V : (I → ℝ) → ℝ} {x : I → ℝ} {s : Finset I} {i : I}
variable {S T : Set (I → ℝ)}

variable {J : Type} {r : Finset J} {f : J → I} {v : ℝ}

variable {D : (I → ℝ) → ℝ}

omit [Fintype I] in
theorem Potential.derivative (h : Potential L V) (d : Direction i V D) (x : I → ℝ) :
    |D x| ≤ L := by
  have e := d x 0
  rw [Pi.single_zero,add_zero] at e
  rw [← Real.norm_eq_abs]
  apply e.le_of_lip' h.pos
  filter_upwards with t
  have q := h.change (x + Pi.single i t) i (-t)
  rw [add_assoc,← Pi.single_add,add_neg_cancel,Pi.single_zero,add_zero,abs_neg] at q
  simp only [Pi.single_zero,add_zero,sub_zero,Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith,h.change x i t⟩

namespace Potential
variable (h : Potential L V) (b : v ∈ Set.Icc (0:ℝ) 1) (hz : 0 < z) (hu : z ≤ 1)
include h b hz hu


theorem step [DecidableEq J] (d : Direction i V D) (c : Continuous D)
    (r : Finset J) (f : J → I) :
    expectation z v V (fun x => x i * mono r f x) =
      z * (∑ j ∈ r, if f j = i then expectation z v V (mono (r.erase j) f) else 0) -
        z*v*expectation z v V (fun x => mono r f x * D x) :=
  h.recurrence b hz hu d c (h.derivative d) r f

theorem stop {n j : ℕ} (d : Direction i V D) (c : Continuous D)
    (f : Fin n → I) (k : 8 ≤ 2*(j+1)+n) :
    Remainder z v L V
      (z^j * expectation z v V (fun x => x i * mono univ f x) -
       z^(j+1) * (∑ l, if f l = i then expectation z v V (mono (univ.erase l) f) else 0))
      (L*coefficient L n) := by
  rw [h.step b hz hu d c]
  have m := Remainder.single (z:=z) (v:=v) (V:=V) (L:=L) f D L c (h.derivative d) k
  have o : 0 ≤ coefficient L n := by unfold coefficient; positivity
  have e := (m.scale (-v)).relax (mul_le_of_le_one_left
    (mul_nonneg h.pos o) (show |-v| ≤ 1 by rw [abs_neg,abs_of_nonneg b.1]; exact b.2))
  convert e using 1
  ring

end Potential

end KSVacuum.Perturbed
