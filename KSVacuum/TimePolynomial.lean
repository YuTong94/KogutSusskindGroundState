import KSVacuum.FiniteHarmonics

/-!
# Finite-range approximants with a geometric error for a fixed forcing
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab

variable {x y p c t : ℝ}
open scoped ComplexConjugate

variable {k m N : ℕ} [NeZero m] [NeZero N] {g f : AxisMap k}
    (h : g.Regular m N) (p' : f.Regular m N)

open scoped InnerProductSpace
open LinearMap

variable {D : ℂ} {B : ℝ} (a : Parameters D c t B)

variable {D' : ℂ} {t' : ℝ} (a' : Parameters D' c t' B) {τ σ : ℝ}

variable {r s : ℝ → ℂ}

def polynomial (g f : AxisMap k) (c B : ℝ) (b : System N m) : ℕ → ℝ → System N m
  | 0, _ => 0
  | n+1, τ =>
    let T := iteration g f c N m τ
    let x := polynomial g f c B b n τ
    x - (stepSize B:ℂ) • T (T x - (metric k c N m).symm b)

theorem polynomial_range (g f : AxisMap k) (hc : 0 < c) (B : ℝ) (b : System N m) (n : ℕ) :
    Band (2*n) (polynomial g f c B b n) := by
  induction n with
  | zero => exact Band.constant _ _
  | succ n ih =>
    have u := (Band.propagate (g := g) (f := f) hc ih).sub
      (Band.constant _ ((metric k c N m).symm b))
    have v := (Band.propagate (g := g) (f := f) hc u).scale (stepSize B:ℂ)
    rw [show 2*(n+1) = 2*n+1+1 by omega]
    exact (ih.mono (by omega)).sub v

include h p' in
theorem polynomial_error (a : Parameters (timePhase τ) c (cos τ) B)
    (v b : System N m) (e : family g f c N m τ v = b) (n : ℕ) :
    graph k c (v - polynomial g f c B b n τ) ≤ rate B ^ n * graph k c v := by
  induction n with
  | zero => simp [polynomial]
  | succ n ih =>
    let T := iteration g f c N m τ
    have z : T v = (metric k c N m).symm b := by rw [← e]; rfl
    let w := polynomial g f c B b n τ
    have eq : v - polynomial g f c B b (n+1) τ =
        v-w-(stepSize B:ℂ) • T (T (v-w)) := by
      change v - (w - (stepSize B:ℂ) • T (T w - (metric k c N m).symm b)) = _
      rw [← z,map_sub T v,← neg_sub (T w) (T v),map_neg,smul_neg]
      abel
    rw [eq,pow_succ',mul_assoc]
    exact (contraction h p' a (v-w)).trans (mul_le_mul_of_nonneg_left ih (rate_range B).1)

theorem norm_size (v : System N m) : ‖v‖ ≤ size k D c t v := by
  obtain ⟨e,b,d,_⟩ := bound_parts (k := k) (D := D) (c := c) (t := t) v
  rw [Prod.norm_def,Prod.norm_def]
  exact max_le e (max_le b d)

def solution (h : g.Regular m N) (p' : f.Regular m N) (hc : 0 < c) (e : scale c ≤ B)
    (b : System N m) (τ : ℝ) := solve h p' (parameters hc e τ) b

include h p' in
theorem polynomial_uniform (hc : 0 < c) (e : scale c ≤ B) (b : System N m) (n : ℕ) (τ : ℝ) :
    ‖solution h p' hc e b τ - polynomial g f c B b n τ‖ ≤
      15 * compareCost B * inverseBound B * rate B ^ n * ‖b‖ := by
  let a := parameters hc e τ
  let v := solution h p' hc e b τ
  have x : size k (timePhase τ) c (cos τ) v ≤
      inverseBound B * (‖b.1‖ + ‖b.2.1‖ + ‖b.2.2‖) :=
    solve_bound h p' a b.1 b.2.1 b.2.2 (norm_nonneg _) (dual_norm b.1)
  have q : ‖b.1‖ + ‖b.2.1‖ + ‖b.2.2‖ ≤ 3 * ‖b‖ := by
    rw [Prod.norm_def,Prod.norm_def]
    generalize ‖b.1‖ = r, ‖b.2.1‖ = s, ‖b.2.2‖ = t
    linarith only [le_max_left r (max s t),(le_max_left s t).trans (le_max_right r (max s t)),
      (le_max_right s t).trans (le_max_right r (max s t))]
  have r : graph k c v ≤ compareCost B * (inverseBound B * (3 * ‖b‖)) :=
    (graph_compare a v).trans (mul_le_mul_of_nonneg_left
      (x.trans (mul_le_mul_of_nonneg_left q (inverse_nonneg _))) (by linarith [compare_ge B]))
  have y := polynomial_error h p' a v b (solve_eq h p' a b) n
  have z := y.trans (mul_le_mul_of_nonneg_left r (pow_nonneg (rate_range B).1 n))
  refine (norm_size (k := k) (D := 0) (c := c) (t := 1) _).trans ((size_le _).trans ?_)
  exact (mul_le_mul_of_nonneg_left z (by norm_num : (0:ℝ) ≤ 5)).trans_eq (by ring)

end KSVacuum.Uneven.Slab
