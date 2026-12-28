import KSVacuum.NeumannConstrained

/-!
# A uniform bound even when the minimizer may lie on a face
-/

noncomputable section
open MeasureTheory Set Finset Real
namespace KSVacuum.Neumann

variable {I : Type} [DecidableEq I] [Fintype I]

open Hessian
variable {B : Box I} {P Q : Potential I} {G : Hessian.Grid I} {α c M C D r V : ℝ} {k : ℕ}
open Cube.Matrix
variable {m x : I → ℝ}

theorem face_anchor {w : I → ℝ} {L : ℝ} (hm : m ∈ B.carrier) (hx : x ∈ B.carrier)
    (e : IsMinOn P.U B.carrier x) (hc : 0 < c) (hl : 0 ≤ L) (i : I) (hi : w i = 0)
    (h : ∀ z ∈ B.carrier, Lower (conjugate (P.jac z) w) c)
    (d : ∑ j, exp (w j)^2 * (P.A j m)^2 ≤ L^2) :
    c * |x i - m i| ≤ L := by
  let u := fun j => exp (w j) * (x j - m j)
  let v := fun j => exp (w j) * (-P.A j m)
  have a : c * (∑ j, u j^2) ≤ ∑ j, u j*v j := by
    simp only [u,v,mul_pow]
    apply (force hm hx h).trans
    refine sum_le_sum fun j _ => ?_
    have k := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (exp (w j)))
      (variational hx e j (m j) ⟨hm.1 j,hm.2 j⟩)
    linarith only [k]
  have a' := anchor_bound hc hl a (by simpa only [v,mul_pow,neg_sq] using d) i
  simpa [u,hi] using a'

/-- The reference vector need only have small gradient. Boundary conditions
on the unknown minimizer are taken into account by the variational inequality. -/
theorem Regular.displacement (h : Regular B P G α c M) (growth : G.Growth V k)
    (hv : 0 ≤ V) (hC : 0 ≤ C) (hm : m ∈ B.carrier) (hx : x ∈ B.carrier)
    (e : IsMinOn P.U B.carrier x) (a : ∀ j, |P.A j m| ≤ C) (i : I) :
    |x i - m i| ≤ 2/c * C * budget V (decay α c M) k := by
  let s := decay α c M
  have b := h m hm
  have hs := b.range
  have f : Remote G α C 0 i (fun j => P.A j m) := by
    intro j
    simpa [max_eq_right (neg_nonpos.mpr (G.nonneg i j))] using a j
  have d := f.norm hs.1 ((half_le_self hs.1.le).trans (hs.2.trans
    (half_le_self b.exponent.le))) growth hv
  have z := face_anchor (w := fun j => -s * G.d i j) hm hx e (half_pos b.gap)
    (mul_nonneg hC (budget_nonneg V s k)) i (by simp [Hessian.Grid.zero])
    (fun z hz => (h z hz).weighted i) (by simpa [neg_mul,s,attenuation] using d)
  apply ((le_div_iff₀' (half_pos b.gap)).mpr z).trans_eq
  unfold s
  ring

omit [DecidableEq I] [Fintype I] in
theorem in_margin {t : ℝ} (a : ∀ j, |x j - m j| ≤ t)
    (b : ∀ j, B.lo j + t < m j ∧ m j + t < B.hi j) (j : I) :
    B.lo j < x j ∧ x j < B.hi j := by
  obtain ⟨h,k⟩ := abs_le.mp (a j)
  constructor <;> linarith [(b j).1,(b j).2]

end KSVacuum.Neumann
