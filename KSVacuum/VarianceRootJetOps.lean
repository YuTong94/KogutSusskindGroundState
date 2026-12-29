import KSVacuum.VarianceRootJet
import KSVacuum.HessianChartSection

/-!
# The mixed derivatives used by the heat recursion
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Perturbed.Variance.Roots

namespace MatchJet
variable {E F H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]
  {z : E} {n r : ℕ} {u v : E → F} {p q : F → H} {f g : E → ℝ}

theorem add {u v : E → ℝ} (a : MatchJet z n f g) (b : MatchJet z n u v) :
    MatchJet z n (fun x => f x + u x) (fun x => g x + v x) :=
  (a.prod b).post (fun y => y.1 + y.2) (by fun_prop)

theorem sub {u v : E → ℝ} (a : MatchJet z n f g) (b : MatchJet z n u v) :
    MatchJet z n (fun x => f x - u x) (fun x => g x - v x) :=
  (a.prod b).post (fun y => y.1 - y.2) (by fun_prop)

theorem mul {u v : E → ℝ} (a : MatchJet z n f g) (b : MatchJet z n u v) :
    MatchJet z n (fun x => f x * u x) (fun x => g x * v x) :=
  (a.prod b).post (fun y => y.1 * y.2) (by fun_prop)

theorem div_const (a : MatchJet z n f g) (r : ℝ) :
    MatchJet z n (fun x => f x / r) (fun x => g x / r) :=
  a.post (fun y => y / r) (by fun_prop)

theorem sum {J : Type} {F G : J → E → ℝ} {S : Finset J}
    (a : ∀ j ∈ S, MatchJet z n (F j) (G j)) :
    MatchJet z n (fun x => ∑ j ∈ S, F j x) (fun x => ∑ j ∈ S, G j x) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact same contDiffAt_const _
  | @insert j S h ih =>
    simp only [sum_insert h]
    exact (a j (mem_insert_self ..)).add (ih fun k hk => a k (mem_insert_of_mem hk))

end MatchJet

open Hessian.Coordinates
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I : Type} [Fintype I] {x : I → ℝ} {z : E} {n r s : ℕ}
  {f g u v : E × (I → ℝ) → ℝ}
  {U V A B : E → Fields I}

def freeGrad (i : I) (f : E × (I → ℝ) → ℝ) (p : E × (I → ℝ)) :=
  grad i (fun y => f (p.1,y)) p.2

theorem freeGrad_germ {p : E × (I → ℝ)} (a : ContDiffAt ℝ ∞ f p) (i : I) :
    freeGrad i f =ᶠ[𝓝 p] fun q => fderiv ℝ f q (0,axis i) := by
  filter_upwards [(a.of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)).eventually (by simp)] with q h
  have u := slice (fun _ : Fin 1 => i) (F := f) (u := q.1) (x := q.2) h
  rw [entry,iteratedFDeriv_one_apply,iteratedFDeriv_one_apply] at u
  exact u

theorem MatchJet.free_grad {p : E × (I → ℝ)} (a : MatchJet p (n+1) f g) (i : I) :
    MatchJet p n (freeGrad i f) (freeGrad i g) := by
  have e := a.diff.post (fun L => L (0,axis i)) (by fun_prop)
  exact e.replacement (freeGrad_germ a.left i) (freeGrad_germ a.right i)

def freeLap (f : E × (I → ℝ) → ℝ) (p : E × (I → ℝ)) :=
  lap (fun y => f (p.1,y)) p.2

def freeJoin (f u : E × (I → ℝ) → ℝ) (p : E × (I → ℝ)) :=
  join (fun y => f (p.1,y)) (fun y => u (p.1,y)) p.2

theorem MatchJet.free_lap {p : E × (I → ℝ)} (a : MatchJet p (n+2) f g) :
    MatchJet p n (freeLap f) (freeLap g) :=
  MatchJet.sum (S := univ) (F := fun i => freeGrad i (freeGrad i f))
    (G := fun i => freeGrad i (freeGrad i g)) (fun i _ => (a.free_grad i).free_grad i)

theorem MatchJet.free_join {p : E × (I → ℝ)}
    (a : MatchJet p (n+1) f g) (b : MatchJet p (n+1) u v) :
    MatchJet p n (freeJoin f u) (freeJoin g v) :=
  MatchJet.sum (S := univ) (F := fun i p => freeGrad i f p * freeGrad i u p)
    (G := fun i p => freeGrad i g p * freeGrad i v p)
    (fun i _ => (a.free_grad i).mul (b.free_grad i))

theorem MatchJet.fix_free (a : MatchJet (z,x) n f g) :
    MatchJet z n (fun y => f (y,x)) (fun y => g (y,x)) :=
  (MatchJet.same (u := fun y => (y,x)) (z := z) (by fun_prop) n).comp a

end KSVacuum.Perturbed.Variance.Roots
