import KSVacuum.TiltedDensity

/-!
# Variation in the sum of coordinate distances
-/

noncomputable section
open Finset Real MeasureTheory
namespace KSVacuum.Perturbed

variable {I : Type} [Fintype I] [DecidableEq I]
variable {z L R a : ℝ} {V : (I → ℝ) → ℝ} {x : I → ℝ} {s : Finset I} {i : I}
variable {S T : Set (I → ℝ)}

def sumDist (x y : I → ℝ) := ∑ i, dist (x i) (y i)

omit [DecidableEq I] in
theorem sumDist_pos (x y : I → ℝ) : 0 ≤ sumDist x y :=
  sum_nonneg (fun _ _ => dist_nonneg)

omit [DecidableEq I] in
theorem sumDist_self (x : I → ℝ) : sumDist x x = 0 := by simp [sumDist]

omit [DecidableEq I] in
theorem sumDist_add (x y w : I → ℝ) : sumDist x w ≤ sumDist x y + sumDist y w := by
  rw [sumDist,sumDist,sumDist,← sum_add_distrib]
  exact sum_le_sum (fun _ _ => dist_triangle ..)

omit [DecidableEq I] in
theorem sumDist_bound (x y : I → ℝ) : sumDist x y ≤ Fintype.card I * dist x y := by
  have w := sum_le_sum (s:=univ) (fun i _ => dist_le_pi_dist x y i)
  simpa [sumDist] using w

theorem sumDist_step (x : I → ℝ) (i : I) (t : ℝ) : sumDist (x + Pi.single i t) x = |t| := by
  have w (j : I) : dist ((x + Pi.single i t : I → ℝ) j) (x j) =
      if j = i then |t| else 0 := by
    by_cases p : j = i <;> simp [p]
  simp_rw [sumDist,w]
  simp

structure Variation (S : Set (I → ℝ)) (L : ℝ) (V : (I → ℝ) → ℝ) : Prop where
  pos : 0 ≤ L
  estimate : ∀ x ∈ S, ∀ y ∈ S, V x ≤ V y + L*sumDist x y

omit [DecidableEq I] in
theorem Variation.lipschitz (h : Variation S L V) :
    LipschitzOnWith (L * Fintype.card I).toNNReal V S := by
  have p := h.pos
  apply lipschitzOnWith_iff_dist_le_mul.mpr
  intro x hx y hy
  rw [Real.dist_eq,Real.coe_toNNReal _ (by positivity),mul_assoc,abs_le]
  have u := mul_le_mul_of_nonneg_left (sumDist_bound x y) p
  have v := mul_le_mul_of_nonneg_left (sumDist_bound y x) p
  rw [dist_comm y x] at v
  constructor <;> linarith [h.estimate x hx y hy,h.estimate y hy x hx]

end KSVacuum.Perturbed
