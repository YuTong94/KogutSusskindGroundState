import KSVacuum.NeumannForcing
import KSVacuum.NeumannScore

/-!
# Conditional mean forces for two parents agreeing in a neighborhood
-/

noncomputable section
open MeasureTheory Set Finset Real
namespace KSVacuum.Neumann

variable {I : Type} [DecidableEq I] [Fintype I]

open Hessian
variable {B : Box I} {P Q : Potential I} {G : Hessian.Grid I} {α c M C D r V : ℝ} {k : ℕ}

/-- A uniform bound for all common coordinates in the two laws. -/
def Agreement (B : Box I) (P Q : Potential I) (G : Hessian.Grid I)
    (α C D : ℝ) (i : I) : Prop :=
  ∀ z ∈ B.carrier, Remote G α C D i (fun j => Q.A j z - P.A j z)

omit [DecidableEq I] in
theorem Box.abs_avg_le (B : Box I) (U f : Fn I) (h : ∀ x ∈ B.carrier, |f x| ≤ C) :
    |B.avg U f| ≤ C := by
  apply abs_le.mpr
  constructor
  · have e := B.avg_le (U := U) (f := -f) (C := C) (fun x hx => (neg_le_abs _).trans (h x hx))
    rw [map_neg] at e
    linarith
  · exact B.avg_le U fun x hx => (le_abs_self _).trans (h x hx)

def sensitivity (α c M C V : ℝ) (k : ℕ) :=
  C * (1 + 2/c * M * budget V (decay α c M) k)

variable (p : I → Prop) [DecidablePred p] {x : Pins p → ℝ}

theorem conditional_response (h : Regular B P G α c M) (l : Regular B Q G α c M)
    (growth : G.Growth V k) (hv : 0 ≤ V) (hr : 0 < r) (i : I)
    (a : Agreement B P Q G α C D i) (hc : 0 < c) (ha : 0 < α) (hm : 0 ≤ M) (hC : 0 ≤ C)
    (hx : x ∈ (B.part p).carrier) :
    let s := decay α c M
    |B.conditioned p (r⁻¹ • Q.U) (P.A i) x - B.conditioned p (r⁻¹ • P.U) (P.A i) x| ≤
      2/c * M * (C * budget V s k * attenuation s D) := by
  let s := decay α c M
  have hs := decay_range ha hc hm
  have e : s/2 ≤ α := (half_le_self hs.1.le).trans (hs.2.trans (half_le_self ha.le))
  have n := mul_nonneg (mul_nonneg hC (budget_nonneg V s k)) (atten_pos s D).le
  have d (j : Free p) : Slope j (sectionFree p x (P.A i)) (sectionFree p x (P.H j.val i)) :=
    slope_free p x j (P.dA j.val i)
  exact response hr hc ((h.stable i).pinned p hx) ((l.stable i).pinned p hx) d hm n
    (fun _ hy => h.restricted_row p i hx hy)
    (fun y hy => (a _ (join_mem p x y hx hy)).restricted hs.1 e p growth hv)

theorem mean_force (h : Regular B P G α c M) (l : Regular B Q G α c M)
    (growth : G.Growth V k) (hv : 0 ≤ V) (hr : 0 < r) (i : I)
    (a : Agreement B P Q G α C D i) (hc : 0 < c) (ha : 0 < α) (hm : 0 ≤ M) (hC : 0 ≤ C)
    (hx : x ∈ (B.part p).carrier) :
    |B.conditioned p (r⁻¹ • Q.U) (Q.A i) x - B.conditioned p (r⁻¹ • P.U) (P.A i) x| ≤
      sensitivity α c M C V k * attenuation (decay α c M) D := by
  let s := decay α c M
  have hs := decay_range ha hc hm
  have e : s/2 ≤ α := (half_le_self hs.1.le).trans (hs.2.trans (half_le_self ha.le))
  have t : |B.conditioned p (r⁻¹ • Q.U) (Q.A i) x - B.conditioned p (r⁻¹ • Q.U) (P.A i) x| ≤
      C * attenuation s D := by
    change |(B.rest p).avg (sectionFree p x (r⁻¹ • Q.U)) (sectionFree p x (Q.A i)) -
      (B.rest p).avg (sectionFree p x (r⁻¹ • Q.U)) (sectionFree p x (P.A i))| ≤ _
    rw [← map_sub]
    exact Box.abs_avg_le _ _ _ fun y hy =>
      (a _ (join_mem p x y hx hy)).at_anchor hC hs.1 e
  have u := conditional_response p h l growth hv hr i a hc ha hm hC hx
  apply (abs_sub_le _ _ _).trans ((add_le_add t u).trans_eq ?_)
  unfold s sensitivity
  ring

end KSVacuum.Neumann
