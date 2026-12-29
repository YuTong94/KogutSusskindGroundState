import KSVacuum.CoverKernelRepetition
import KSVacuum.CoverKernelCoercive

/-!
# Finitely supported coercivity follows from a uniform gap on repetitions
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Hessian.Cover

open Filter Topology Cube.Matrix
variable {X I : Type} {G : Grid X} {A B : X → X → ℝ} {α C D P : ℝ}
variable {c V : ℝ} {k : ℕ}


theorem lower_pull {T : Type} [Fintype T] [Fintype I] {H : Mat I} (h : Lower H c)
    {f : T → I} (e : Function.Injective f) :
    Lower (fun u v => H (f u) (f v)) c := by
  intro x
  let w (i : I) := ∑ u, if f u = i then x u else 0
  have m (v : T) : w (f v) = x v := by simp [w,e.eq_iff]
  have t (g : I → ℝ) : ∑ i, w i * g i = ∑ u, x u * g (f u) := by
    simp only [w,sum_mul,ite_mul,zero_mul]
    rw [sum_comm]
    simp
  have n : ∑ i, w i ^ 2 = ∑ u, x u ^ 2 := by
    simp only [sq]
    rw [t w]
    simp only [m]
  have y (u : T) : act H w (f u) = act (fun a b => H (f a) (f b)) x u := by
    unfold act
    simpa only [mul_comm] using t (H (f u))
  have l := h w
  rw [n,t] at l
  simpa only [y] using l

variable {J : ℕ → Type} [∀ n, Fintype (J n)] [∀ n, DecidableEq (J n)]
variable (q : ∀ n, Period X (J n)) (s : ∀ n, (q n).Separated G n)
  (j : ∀ n, (q n).Compatible A) (h : ∀ n, Lower ((q n).matrix A) c)
include s j h

theorem lower_repetition (a : Rows G α C A) (r : 0 < α) (S : Finset X) :
    Lower (restrict A S) c := by
  intro x
  let f (n : ℕ) (i : S) := (q n).project i
  let H (n : ℕ) (i k : S) := (q n).matrix A (f n i) (f n k)
  have v : Tendsto (fun n => ∑ i : S, x i * act (H n) x i) atTop
      (𝓝 (∑ i : S, x i * act (restrict A S) x i)) := by
    refine tendsto_finsetSum _ fun i _ => Tendsto.const_mul _ ?_
    exact tendsto_finsetSum _ fun k _ => (repetition_limit q s a r j i k).mul_const (x k)
  refine le_of_tendsto_of_tendsto tendsto_const_nhds v ?_
  have i : Function.Injective (fun x : S => (x : X)) := Subtype.val_injective
  filter_upwards [eventually_injective q s i] with n e
  exact lower_pull (h n) e x

theorem coercive_repetition (r : 0 < α) (g : 0 < c) (v : 0 ≤ V)
    (b : ∀ S, (localGrid G S).Growth V k)
    (a : Rows G α C A) (d : Rows G α C (fun x y => A y x)) :
    Coercive G α c C V k A :=
  ⟨r,g,v,b,a,d,lower_repetition q s j h a r⟩

end KSVacuum.Hessian.Cover
