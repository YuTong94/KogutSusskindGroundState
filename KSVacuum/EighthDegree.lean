import KSVacuum.InsertionEstimate

/-!
# Absolute estimates for the stopping terms of total degree at least eight
-/

noncomputable section
open Finset Real MeasureTheory
namespace KSVacuum.Perturbed

variable {I : Type} [Fintype I] [DecidableEq I]
variable {z L R a : ℝ} {V : (I → ℝ) → ℝ} {x : I → ℝ} {s : Finset I} {i : I}
variable {S T : Set (I → ℝ)}

variable {J : Type} {r : Finset J} {f : J → I} {v : ℝ}

theorem stopping_power {j n : ℕ} (hz : 0 < z) (hu : z ≤ 1) (l : 8 ≤ 2*j+n) :
    z^j*(√z)^n ≤ z^4 := by
  have p := pow_le_pow_of_le_one (sqrt_nonneg z) (sqrt_le_one.mpr hu) l
  rwa [pow_add,pow_mul,show 8 = 2*4 from rfl,pow_mul,sq_sqrt hz.le] at p

inductive Remainder (z v L : ℝ) (V : (I → ℝ) → ℝ) : ℝ → ℝ → Prop
  | zero : Remainder z v L V 0 0
  | single {n j : ℕ} (f : Fin n → I) (D : (I → ℝ) → ℝ) (B : ℝ)
      (d : Continuous D) (q : ∀ x, |D x| ≤ B) (l : 8 ≤ 2*j+n) :
      Remainder z v L V (z^j*expectation z v V (fun x => mono univ f x * D x))
        (B*coefficient L n)
  | add {x y A B : ℝ} (a : Remainder z v L V x A) (b : Remainder z v L V y B) :
      Remainder z v L V (x+y) (A+B)
  | scale {x A : ℝ} (c : ℝ) (a : Remainder z v L V x A) :
      Remainder z v L V (c*x) (|c| * A)
  | relax {x A B : ℝ} (a : Remainder z v L V x A) (w : A ≤ B) :
      Remainder z v L V x B

theorem Remainder.bound {E C : ℝ} (r : Remainder z v L V E C) (h : Potential L V)
    (b : v ∈ Set.Icc (0:ℝ) 1) (hz : 0 < z) (hu : z ≤ 1) :
    |E| ≤ C*z^4 := by
  induction r with
  | zero => simp
  | @single n j f D B d q l =>
    have p := h.insertion b hz hu univ f d q
    rw [card_univ,Fintype.card_fin] at p
    rw [abs_mul,abs_of_nonneg (pow_nonneg hz.le j)]
    apply (mul_le_mul_of_nonneg_left p (pow_nonneg hz.le j)).trans
    have o := (abs_nonneg _).trans (q 0)
    have u : 0 ≤ coefficient L n := by unfold coefficient; positivity
    exact (show z^j * (B * (coefficient L n * (√z)^n)) =
      B*coefficient L n * (z^j*(√z)^n) by ring).trans_le
      (mul_le_mul_of_nonneg_left (stopping_power hz hu l) (by positivity))
  | add _ _ x y =>
    rw [add_mul]
    exact (abs_add_le ..).trans (add_le_add x y)
  | scale c _ x =>
    rw [abs_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left x (abs_nonneg _)
  | relax _ w x => exact x.trans (mul_le_mul_of_nonneg_right w (by positivity))

omit [DecidableEq I] in
theorem Remainder.sum {x C : J → ℝ} (g : ∀ j ∈ r, Remainder z v L V (x j) (C j)) :
    Remainder z v L V (∑ j ∈ r, x j) (∑ j ∈ r, C j) := by
  classical
  induction r using Finset.induction_on with
  | empty => simpa using (Remainder.zero (z:=z) (v:=v) (L:=L) (V:=V))
  | @insert j t p ih =>
    rw [sum_insert p,sum_insert p]
    exact (g j (mem_insert_self ..)).add (ih (fun k m => g _ (mem_insert_of_mem m)))

end KSVacuum.Perturbed
