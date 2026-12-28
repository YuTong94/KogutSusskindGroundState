import KSVacuum.SlabShell

/-!
# Joint exponential estimates for the local square norm of a minimizing column
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab

open scoped InnerProductSpace ComplexConjugate
open LinearMap
variable {k m N : ℕ} [NeZero m] [NeZero N] {g f : AxisMap k}
variable {D : ℂ} {B c t ε δ : ℝ} (h : g.Regular m N) (p' : f.Regular m N)
  (a : Parameters D c t B)
variable {T : ℕ} {i j : Link m}

variable {I : Type} [Fintype I]

def window (s : Finset I) (u : EuclideanSpace ℂ I) := √(∑ x ∈ s, ‖u x‖^2)

omit [Fintype I] in
theorem window_nonneg (s : Finset I) (u : EuclideanSpace ℂ I) : 0 ≤ window s u :=
  sqrt_nonneg _

theorem weighted_window (ω : I → ℝ) (u : EuclideanSpace ℂ I) (s : Finset I)
    (r : ℝ) (l : ∀ x ∈ s, r ≤ ω x) : exp r * window s u ≤ ‖scaleMap ω u‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mul_pow,window,sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _),
    EuclideanSpace.norm_sq_eq,mul_sum]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ s) fun _ _ _ => sq_nonneg _)
  refine sum_le_sum fun x hx => ?_
  change _ ≤ ‖(exp (ω x):ℂ) * u x‖^2
  rw [norm_mul,Complex.norm_real,norm_of_nonneg (exp_pos _).le,mul_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (exp_pos _).le (exp_le_exp.mpr (l x hx)) _) (sq_nonneg _)

def Nearby (g f : AxisMap k) (x : ZMod m × ZMod m) (R : ℝ) (s : Finset (Link N)) :=
  ∀ j ∈ s, (PlaneGrid N).d (anchor g f N x) j.2 ≤ k*R

variable {R : ℝ} {s : Finset (Link N)} {x : ZMod m × ZMod m}

omit [NeZero m] [NeZero N] in
theorem Nearby.lower (l : Nearby g f x R s) {β : ℝ} (hp : 0 ≤ β)
    (z : ZMod N × ZMod N) (j : Link N) (hj : j ∈ s) :
    coarseProfile g f β z x - β*R ≤ profile k β z j.2 := by
  have v := (le_abs_self _).trans (profile_bound (k := k) z (anchor g f N x) j.2 hp)
  have e := v.trans (mul_le_mul_of_nonneg_left (l j hj) (by positivity))
  have hk : (k:ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by have := g.large; omega)
  rw [← mul_assoc,div_mul_cancel₀ _ hk] at e
  rw [sub_le_comm]
  exact e

variable (hc : 0 < c) (e : scale c ≤ B)

theorem local_response (l : Nearby g f x R s) (i : Link m) (σ : ℝ) (d : Fin T) :
    window s (columnResponse h p' hc e i σ d).1 ≤
      jointBound B * exp (spatialExponent B * R) * exp (-(jointExponent B * travel i x d)) := by
  have p := (scale_pos hc).trans_le e
  let z := anchor g f N i.2
  let u := columnResponse h p' hc e i σ d
  let w := weights g f (spatialExponent B) z m
  have b := (norm_fst_le (w.up u)).trans (columnResponse_norm h p' hc e i σ d)
  have a := weighted_window (fun j : Link N => profile k (spatialExponent B) z j.2) u.1 s _
    (l.lower (half_pos (spatialRate_pos p)).le z)
  have q := travel_lower h p' p i x d
  rw [mul_assoc,← exp_add, show spatialExponent B * R + -(jointExponent B * travel i x d) =
    -((jointExponent B * travel i x d - timeRate B * timeDistance d - spatialExponent B * R)
    + timeRate B * timeDistance d) by ring]
  apply point_weighted (window_nonneg _ _) _ (b := coarseProfile g f (spatialExponent B) z x -
    spatialExponent B * R)
  · rw [← neg_mul]
    exact a.trans b
  unfold z
  linarith only [q]

end KSVacuum.Uneven.Slab
