import KSVacuum.CutTrace

/-!
# Passing one marked product through a spectral cutoff

Every heat spacing is strictly positive. A quadratic moment at that
spacing follows from trace finiteness at half the spacing.
-/

noncomputable section
open Filter Topology Real
namespace KSVacuum.Insertion

open Matrix TracePower
open scoped Matrix.Norms.Operator

variable {r a E : ℕ → ℝ} {B W : Entries} {b w : ℕ → Entries}

structure Approx (r : ℕ → ℝ) (b : ℕ → Entries) (B : Entries) : Prop where
  bounded : ∀ n, Fits r (b n)
  limit : ∀ i j, Tendsto (fun n => b n i j) atTop (𝓝 (B i j))

theorem Fits.approx (h : Fits r B) : Approx r (fun _ => B) B :=
  ⟨fun _ => h, fun _ _ => tendsto_const_nhds⟩

theorem Approx.padded (h : Approx r b B) : Approx r (fun n => restrict n (b n)) B := by
  constructor
  · intro n i j
    by_cases e : i < n ∧ j < n
    · rw [restrict,ite_eq_left e]
      exact h.bounded n i j
    · rw [restrict,ite_eq_right e,abs_zero]
      exact (abs_nonneg _).trans (h.bounded n i j)
  · intro i j
    apply (h.limit i j).congr'
    filter_upwards [eventually_gt_atTop i,eventually_gt_atTop j] with n hi hj
    exact (ite_eq_left ⟨hi,hj⟩).symm

theorem Envelope.trace_limit (h : Envelope a r) (hb : Approx r b B) (hw : Approx r w W)
    (l : ℕ) : Tendsto (fun n =>
      trace ((compress n (b n) * weights a n)^l * compress n (w n) * weights a n))
        atTop (𝓝 (marked a B W l)) := by
  simp_rw [← trace_on]
  exact h.marked_limit hb.padded.bounded hw.padded.bounded hb.padded.limit hw.padded.limit l

def radius (E : ℕ → ℝ) (C : ℝ) (i : ℕ) := C * (1 + E i)

theorem decay_moment {δ C u : ℝ} (hd : 0 < δ) (hu : 0 ≤ u) :
    exp (-δ * u) * (C * (1 + u))^2 ≤
      (C * (1 + 4/δ))^2 * exp (-(δ/2)*u) := by
  have b : 1 + u ≤ (1 + 4/δ)*exp (δ/4*u) := by
    have d := Real.add_one_le_exp (δ/4*u)
    have v : 0 ≤ δ/4*u := by positivity
    have e : u ≤ 4/δ * exp (δ/4*u) := by
      apply le_trans (b := 4/δ * (δ/4*u)) (le_of_eq (by field_simp))
      gcongr
      linarith
    rw [add_mul,one_mul]
    linarith
  calc
    _ ≤ exp (-δ*u) * (C^2 * ((1 + 4/δ)*exp (δ/4*u))^2) := by
      rw [mul_pow]; gcongr
    _ = _ := by
      rw [mul_pow (1+_),sq (exp _),← exp_add]
      rw [show -(δ/2)*u = -δ*u+(δ/4*u+δ/4*u) by ring,exp_add (-δ*u)]
      ring

theorem envelope {δ C : ℝ} (hd : 0 < δ) (hC : 0 ≤ C) (he : ∀ i, 0 ≤ E i)
    (hs : Summable (decay E (δ/2))) : Envelope (decay E δ) (radius E C) where
  pos _ := (exp_pos _).le
  radius i := by unfold radius; have := he i; positivity
  sum := Summable.of_nonneg_of_le (fun _ => mul_nonneg (exp_pos _).le (sq_nonneg _))
    (fun i => decay_moment hd (he i)) (hs.mul_left _)

end KSVacuum.Insertion
