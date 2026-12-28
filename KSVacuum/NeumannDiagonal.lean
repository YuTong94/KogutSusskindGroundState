import KSVacuum.NeumannCalculus
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Continuous coordinate derivatives give derivatives along every segment
-/

noncomputable section
open Set Finset Real
namespace KSVacuum.Neumann

variable {I : Type}

open Filter Topology ContinuousLinearMap

/-- Use both partial derivatives of a bivariate auxiliary function. -/
theorem diagonal_deriv (f : ℝ → ℝ → ℝ) (a b : ℝ × ℝ → ℝ)
    (ha : Continuous a) (hb : Continuous b)
    (p : ∀ x y, HasDerivAt (fun t => f t y) (a (x,y)) x)
    (q : ∀ x y, HasDerivAt (f x) (b (x,y)) y) (t : ℝ) :
    HasDerivAt (fun u => f u u) (a (t,t) + b (t,t)) t := by
  have h := hasStrictFDerivAt_uncurry_coprod (𝕜 := ℝ) (u := (t,t)) (f := f)
    (f₁ := fun x y => toSpanSingleton ℝ (a (x,y)))
    (f₂ := fun x y => toSpanSingleton ℝ (b (x,y)))
    (Eventually.of_forall fun v => (p v.1 v.2).hasFDerivAt)
    (Eventually.of_forall fun v => (q v.1 v.2).hasFDerivAt)
    (((toSpanSingletonLIE ℝ ℝ).continuous.comp ha).continuousAt)
    (((toSpanSingletonLIE ℝ ℝ).continuous.comp hb).continuousAt)
  have e := h.hasFDerivAt.comp_hasDerivAt (f := fun u : ℝ => (u,u)) t
    (HasDerivAt.prodMk (hasDerivAt_id' t) (hasDerivAt_id' t))
  change HasDerivAt (fun u => f u u) ((1 : ℝ) • a (t,t) + (1 : ℝ) • b (t,t)) t at e
  simpa using e

variable [DecidableEq I]

def path (s : Finset I) (x y : I → ℝ) (t : ℝ) (j : I) :=
  if j ∈ s then x j + t * y j else x j

theorem path_cont (s : Finset I) (x y : I → ℝ) : Continuous (path s x y) := by
  apply continuous_pi
  intro j
  by_cases h : j ∈ s <;> simp only [path,h,↓reduceIte] <;> fun_prop

theorem path_insert (s : Finset I) (i : I) (x y : I → ℝ) (t : ℝ) :
    path (insert i s) x y t = Function.update (path s x y t) i (x i + t * y i) := by
  funext j
  by_cases h : j = i
  · subst j; simp [path]
  · simp [path, h, Function.update_of_ne]

theorem path_update (s : Finset I) (i : I) (hi : i ∉ s) (x y : I → ℝ) (u t : ℝ) :
    path s (Function.update x i u) y t = Function.update (path s x y t) i u := by
  funext j
  by_cases h : j = i
  · subst j; simp [path, hi]
  · simp [path, h, Function.update_of_ne]

theorem along {f : Fn I} {g : I → Fn I} (d : ∀ i, Slope i f (g i))
    (s : Finset I) (x y : I → ℝ) (t : ℝ) :
    HasDerivAt (fun u => f (path s x y u)) (∑ i ∈ s, g i (path s x y t) * y i) t := by
  induction s using Finset.induction_on generalizing x t with
  | empty =>
    have h (u : ℝ) : path ∅ x y u = x := by ext; simp [path]
    simpa [h] using hasDerivAt_const t (f x)
  | @insert i s hi ih =>
    let z := fun (p : ℝ × ℝ) => Function.update (path s x y p.1) i (x i + p.2 * y i)
    have hz : Continuous z :=
      (continuous_update (A := fun _ => ℝ) i).comp
        (((path_cont s x y).comp continuous_fst).prodMk (by fun_prop))
    let a := fun p => ∑ j ∈ s, g j (z p) * y j
    let b := fun p => g i (z p) * y i
    have r := diagonal_deriv (fun u v => f (z (u,v))) a b
      (by unfold a; fun_prop) (by unfold b; fun_prop) (by
        intro u v
        simpa only [path_update s i hi, a, z] using ih (Function.update x i (x i + v*y i)) u)
      (by
        intro u v
        have e := ((hasDerivAt_id' v).mul_const (y i)).const_add (x i)
        rw [one_mul] at e
        exact (d i (path s x y u) _).comp v e) t
    simp only [sum_insert hi, path_insert]
    rw [add_comm]
    exact r

theorem directional [Fintype I] {f : Fn I} {g : I → Fn I} (d : ∀ i, Slope i f (g i))
    (x y : I → ℝ) (t : ℝ) :
    HasDerivAt (fun u : ℝ => f (x + u • y)) (∑ i, g i (x + t • y) * y i) t := by
  have e (u : ℝ) : path univ x y u = x + u • y := by ext; simp [path]
  simpa only [e] using along d univ x y t

end KSVacuum.Neumann
