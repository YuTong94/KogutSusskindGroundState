import KSVacuum.RectInfluenceSeparation

/-!
# The derivative majorant with an additional exponential in the distance to the exterior
-/

noncomputable section
open Filter Topology MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas Hessian Hessian.Coordinates Finset Real
variable {k n m l r N M T S : ℕ}
  {v : Vert n m l} {V : Edge n m l → GroupQ}
  {X : Edge n m l → Color}
  [NeZero n] [NeZero m] [NeZero l]
  {R α C : ℝ} {K : ℕ → ℝ} {F : (Edge n m l → Color) → ℝ}
variable {β D : ℝ} {Z : Finset (Vert n m l)} (z : Z.Nonempty)
  {W : Edge n m l → GroupQ} (u : Outside Z V W)
  {H : (Edge n m l → Color) → ℝ} (j : Fin r → Label n m l) (b : Fin (r+1))
variable (g₁ : Influence v R α C K F) (g₂ : Influence v R α C K H)
  (exterior : ∀ S, Agree v S V W →
    ‖iteratedFDeriv ℝ r F 0 - iteratedFDeriv ℝ r H 0‖ ≤
      tailPrice C R K r * exp (-(α*S/2^r)))

def changedPrice (C R α : ℝ) (K : ℕ → ℝ) (r : ℕ) :=
  (2*componentPrice C R α K r + tailPrice C R K r) * exp (4*influenceExponent α r)

include g₁ g₂ u exterior in
theorem changed (hr : 0 < r) :
    exp (influenceExponent α r * distanceTo Z z (withOutput v j b)) *
      |linkEntry F j - linkEntry H j| ≤
      majorant v (changedPrice C R α K r) (influenceExponent α r/2) j := by
  let L := distanceTo Z z v
  let M := reachLabel v j
  let B := influenceExponent α r
  let A := componentPrice C R α K r
  let D := tailPrice C R K r
  have e : 0 ≤ A := g₁.price_nonneg _
  have d : 0 ≤ D := interpolated_nonneg g₁.radius g₁.size _ _
  have p : 0 < B := by have := g₁.rate; unfold B influenceExponent; positivity
  let y := distanceTo Z z (withOutput v j b)
  have h : (y : ℝ) ≤ (L:ℝ)+M := by exact_mod_cast distance_label (v := v) z j b
  change exp (B*y) * _ ≤ (2*A+D) * exp (4*B) * exp (-(4*(B/2))*M)
  rw [mul_assoc (2*A+D),← exp_add]
  by_cases t : L ≤ M
  · have m := (abs_sub _ _).trans (add_le_add (g₁.dominates hr j) (g₂.dominates hr j))
    change _ ≤ A * exp (-(4*B)*M) + A * exp (-(4*B)*M) at m
    refine (mul_le_mul_of_nonneg_left m (exp_pos _).le).trans ?_
    rw [← add_mul,← two_mul,mul_left_comm,← exp_add]
    apply mul_le_mul (le_add_of_nonneg_right d) _ (exp_pos _).le (by positivity)
    apply exp_le_exp.mpr
    linarith [mul_le_mul_of_nonneg_left h p.le,
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr t) p.le]
  · have l : L-1 < L := by omega
    have m := (difference_entry j F H).trans (exterior _ (outside_agree z u l))
    refine (mul_le_mul_of_nonneg_left m (exp_pos _).le).trans ?_
    rw [mul_left_comm,← exp_add]
    apply mul_le_mul (le_add_of_nonneg_left (show 0 ≤ 2*A by positivity)) _
      (exp_pos _).le (by positivity)
    apply exp_le_exp.mpr
    have id : α * ((L-1:ℕ):ℝ) / 2^r = 4*B*((L:ℝ)-1) := by
      rw [Nat.cast_sub (by omega),Nat.cast_one]
      unfold B influenceExponent
      ring
    rw [id]
    linarith [mul_le_mul_of_nonneg_left h p.le,
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (le_of_not_ge t)) p.le]

end KSVacuum.Haar.Forest.Rect.Mesh
