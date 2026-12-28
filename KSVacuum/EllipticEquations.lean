import KSVacuum.EllipticLattice

/-!
# Taking absolute values and coupling neighboring lattice equations
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open scoped InnerProductSpace ComplexConjugate
variable {k N : ℕ} [NeZero N] {a H δ : ℝ}
variable {e f : Site N} {u r : Site N → ℂ} {w : Site N → ℝ}

def Equation (e f : Site N) (a : ℝ) (k : ℕ) (u r : Site N → ℂ) :=
  ∀ x, (a:ℂ)^2 * u x - (k:ℂ)^2 * lap u e f x = r x

theorem solved (ha : 0 < a) (k : ℕ) (v : Nodes N) :
    Equation (east N) (north N) a k (massiveInv k N a v) v :=
  equation ha k v

omit [NeZero N]

theorem Equation.swap (h : Equation e f a k u r) : Equation f e a k u r := by
  intro x
  rw [lap_swap]
  exact h x

def near {A : Type} [AddCommMonoid A] (u : Site N → A) (e f x : Site N) :=
  u (x+e) + u (x-e) + u (x+f) + u (x-f)

theorem near_lap (w : Site N → ℝ) (e f x : Site N) :
    near w e f x = lap w e f x + 4*w x := by
  unfold near lap diff2
  ring

theorem bound_of_eq {x y z : ℂ} {A : ℝ} (p : 0 ≤ A) (k : ℕ)
    (q : (A:ℂ)*x = y + (k:ℂ)^2 * z) :
    A * ‖x‖ ≤ ‖y‖ + (k:ℝ)^2 * ‖z‖ := by
  have s := (congrArg norm q).le.trans (norm_add_le _ _)
  rwa [norm_mul,Complex.norm_real,norm_of_nonneg p,norm_mul,norm_pow,Complex.norm_natCast] at s

theorem Equation.subsolution (h : Equation e f a k u r) (x : Site N) :
    (a^2+4*(k:ℝ)^2) * ‖u x‖ ≤ ‖r x‖ + (k:ℝ)^2 * near (fun i => ‖u i‖) e f x := by
  have d : ((a^2+4*(k:ℝ)^2:ℝ):ℂ) * u x = r x + (k:ℂ)^2 * near u e f x := by
    rw [← h x]
    unfold near lap diff2
    push_cast
    ring
  apply (bound_of_eq (by positivity) k d).trans
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  unfold near
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)

def increment (u : Site N → ℂ) (e x : Site N) (s : ℕ) := u (x+s•e) - u x

def six {A : Type} [AddCommMonoid A] (e f : Site N) (d : Site N → ℕ → A)
    (x : Site N) (s : ℕ) :=
  d x (s+1) + d x (s-1) + d (x+e) (s-1) + d (x-e) (s+1) + d (x+f) s + d (x-f) s

theorem six_norm (e f : Site N) (d : Site N → ℕ → ℂ) (x : Site N) (s : ℕ) :
    ‖six e f d x s‖ ≤ six e f (fun y j => ‖d y j‖) x s := by
  unfold six
  repeat' first | exact le_rfl | exact norm_add_le _ _ |
    apply (norm_add_le _ _).trans; apply add_le_add

theorem Equation.couple (h : Equation e f a k u r) (x : Site N) {s : ℕ} (hs : 0 < s) :
    ((a^2+6*(k:ℝ)^2:ℝ):ℂ) * increment u e x s =
      increment r e x s + (k:ℂ)^2 * six e f (increment u e) x s := by
  cases s with
  | zero => omega
  | succ j =>
    simp only [six,increment,Nat.succ_sub_one,succ_nsmul]
    rw [← h x,← h (x+(j•e+e))]
    unfold lap diff2
    push_cast
    rw [show x+(j•e+e)-e = x+j•e by abel,
      show x+(j•e+e)+e = x+(j•e+e+e) by abel,
      show x+e+j•e = x+(j•e+e) by abel,
      show x-e+(j•e+e+e) = x+(j•e+e) by abel,
      show x+f+(j•e+e) = x+(j•e+e)+f by abel,
      show x-f+(j•e+e) = x+(j•e+e)-f by abel]
    ring

theorem Equation.coupled (h : Equation e f a k u r) (x : Site N) {s : ℕ} (hs : 0 < s) :
    (a^2+6*(k:ℝ)^2) * ‖increment u e x s‖ ≤
      ‖increment r e x s‖ + (k:ℝ)^2 * six e f (fun y j => ‖increment u e y j‖) x s :=
  (bound_of_eq (by positivity) k (h.couple x hs)).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (six_norm ..) (sq_nonneg _)))

end KSVacuum.Uneven.Slab.Elliptic
