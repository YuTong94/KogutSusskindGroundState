import KSVacuum.RectJetDetour

/-!
# Uniform link derivative rates for the rectangular forest fixing
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.Jets

open Atlas
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : E}
    {k n m l r N M T : ℕ} {C D K : ℝ}
    {U : E → Edge N M T → GroupQ} (h : ∀ e, AtLink r u (fun t => U t e) D)
    (x : Vert N M T) (i : Fin 3) (a b d : ℤ)
    (P : Mesh k N M T n m l) (v : Vert n m l) (p : Port)
variable [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]
variable {V I : Type} {t : Tree V} (L : Routing t I) {F : E → I → GroupQ}
  (q : ∀ e, AtLink r u (fun a => F a e) D)

include q in
theorem oriented_local (j : t.Inside) :
    AtLink r u (fun a => L.oriented (F a) j) D := by
  by_cases y : L.forward j = true
  · simp only [Routing.oriented,y,ite_true]
    exact q _
  simp only [Routing.oriented,ite_eq_right y]
  exact (q _).inv

include q in
theorem gauge_local (j : V) (b : 0 ≤ D) :
    AtLink r u (fun a => t.gauge (L.oriented (F a)) j) (t.d j * D) := by
  induction j using (measure t.d).wf.induction with
  | h j ih =>
    by_cases y : t.d j = 0
    · simp only [t.at_root _ j y]
      exact .const _ (by positivity)
    have e (a) := t.at_step (L.oriented (F a)) ⟨j,y⟩
    simp only at e
    simp only [e]
    refine ((oriented_local L q _).mul (ih _ (t.drop j y))).mono ?_
    have w : (t.d (t.p j):ℝ) + 1 ≤ t.d j := by exact_mod_cast t.drop j y
    linarith [mul_le_mul_of_nonneg_right w b]

def fixedRate (k : ℕ) : ℝ := 2*(3*k+1)+1

theorem fixedRate_pos (k : ℕ) : 0 < fixedRate k := by unfold fixedRate; positivity

include h in
theorem fixed_local (e : Edge N M T) :
    AtLink r u (fun t => P.routing.fixed (U t) e) (fixedRate k * D) := by
  have w := (h e).scale
  refine (((gauge_local P.routing h e.1 w).inv.mul (h e)).mul
    (gauge_local P.routing h (tip e) w)).mono ?_
  have z (j : Vert N M T) : (P.forest.d j:ℝ) ≤ 3*k+1 := by
    change (P.height j:ℝ) ≤ _
    exact_mod_cast P.height_bound j
  unfold fixedRate
  linarith [mul_le_mul_of_nonneg_right (z e.1) w,mul_le_mul_of_nonneg_right (z (tip e)) w]

end KSVacuum.Haar.Forest.Rect.Jets
