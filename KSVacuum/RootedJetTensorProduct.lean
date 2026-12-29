import KSVacuum.RootedJetBound

/-!
# Exact tensor product of the slot sums without any intermediate cutoff
-/

noncomputable section
open Filter Topology Finset Real
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.TreeChart.Series

open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow
variable {j r : ℕ} {α C B p : ℝ} {x v : Energy.Lattice}
  {L : Slot → Slot → ℝ} {f : Slots r → ℝ}
variable (a : 0 < α) (h : 0 ≤ C) (hp : 2 ≤ p) (hr : 0 < r)
open Hessian.Cover
variable {K : Slots r → Slots r → ℝ} {D : ℝ}

theorem pair_sums {A B : Type} {f : A → ℝ} {g : B → ℝ} {a b : ℝ}
    (h : HasSum f a) (k : HasSum g b) :
    HasSum (fun y : A × B => f y.1 * g y.2) (a*b) := by
  have u : Summable (fun i => ‖f i‖) := h.summable.norm
  have v : Summable (fun i => ‖g i‖) := k.summable.norm
  exact h.mul k (summable_mul_of_summable_norm (f := f) (g := g) u v)

theorem all_slots {T : Type} (u : Fin r → T → ℝ) (b : Fin r → ℝ)
    (h : ∀ i, HasSum (u i) (b i)) :
    HasSum (fun q : Fin r → T => ∏ i, u i (q i)) (∏ i, b i) := by
  induction r with
  | zero => simp
  | succ d ih =>
    have z := ih (fun i => u i.succ) (fun i => b i.succ) (fun i => h i.succ)
    have c := pair_sums (h 0) z
    rw [Fin.prod_univ_succ]
    apply (Fin.consEquiv (fun _ : Fin (d+1) => T)).hasSum_iff.mp
    refine c.congr_fun ?_
    intro y
    simp only [Fin.consEquiv_apply,Function.comp_apply,Fin.prod_univ_succ,
      Fin.cons_zero,Fin.cons_succ]

variable {L' : Slot → Slot → ℝ}

def rowCompose (L L' : Slot → Slot → ℝ) (i q : Slot) := ∑' t, L i t * L' t q

theorem compose_kernel (s : ∀ i q, Summable (fun t => L i t * L' t q))
    (I q : Slots r) :
    HasSum (fun J => Local.kernel L I J * Local.kernel L' J q)
      (Local.kernel (rowCompose L L') I q) := by
  simp only [Local.kernel,← prod_mul_distrib]
  exact all_slots (fun i t => L (I i) t * L' t (q i)) _ (fun i => (s (I i) (q i)).hasSum)

end KSVacuum.Haar.Forest.Rect.TreeChart.Series
