import KSVacuum.RootedJetBound

/-!
# Adding, scaling, and passing to limits in the infinite slot norm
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

namespace WithinBudget

theorem mono (b : WithinBudget α x f B) (u : B ≤ D) : WithinBudget α x f D :=
  ⟨b.1,b.2.trans u⟩

theorem scale (b : WithinBudget α x f B) (u : 0 ≤ D) :
    WithinBudget α x (fun q => D * f q) (D*B) := by
  apply budget_of_finset
  intro s
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (b.finset s) u)
  rw [mul_sum]
  exact sum_le_sum fun i _ => by rw [abs_mul,abs_of_nonneg u,mul_left_comm]

theorem add {g : Slots r → ℝ} (b : WithinBudget α x f B) (d : WithinBudget α x g D) :
    WithinBudget α x (f+g) (B+D) := by
  apply budget_of_finset
  intro s
  refine le_trans ?_ (add_le_add (b.finset s) (d.finset s))
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [Pi.add_apply,← mul_add]
  exact mul_le_mul_of_nonneg_left (abs_add_le ..) (exp_pos _).le

theorem sum {I : Type} (s : Finset I) {F : I → Slots r → ℝ} {c : I → ℝ}
    (b : ∀ i ∈ s, WithinBudget α x (F i) (c i)) :
    WithinBudget α x (fun q => ∑ i ∈ s, F i q) (∑ i ∈ s, c i) := by
  apply budget_of_finset
  intro t
  refine le_trans ?_ (sum_le_sum fun i hi => (b i hi).finset t)
  rw [sum_comm (s := s)]
  refine sum_le_sum fun q _ => ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs ..) (exp_pos _).le

theorem limit {I : Type} {u : Filter I} [u.NeBot] {F : I → Slots r → ℝ}
    (b : ∀ᶠ i in u, WithinBudget α x (F i) B)
    (e : ∀ q, Tendsto (fun i => F i q) u (𝓝 (f q))) : WithinBudget α x f B := by
  apply budget_of_finset
  intro s
  exact le_of_tendsto (tendsto_finsetSum s (fun q _ => (e q).abs.const_mul _))
    (b.mono fun _ w => w.finset s)

end WithinBudget

end KSVacuum.Haar.Forest.Rect.TreeChart.Series
