import KSVacuum.RootedJetTensorProduct
import KSVacuum.RootedJetFubini

/-!
# Composition of the diagonal on countably many intermediate slots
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
variable {y : Energy.Lattice} {L' : Slot → Slot → ℝ} {q : ℝ}
  (m : SlotRows C α p x y L) (n : SlotRows C α q y v L') (hq : 2 ≤ q)
  (b : WithinBudget α x f B)

namespace SlotRows

include h hp a in
theorem kernel_cost : 0 ≤ Local.rowCost α r * (Local.amplitude C p)^r :=
  mul_nonneg (Local.rowCost_nonneg a r) (pow_nonneg (Local.amp_nonneg h hp) _)

include a h hp m

include hr b in
theorem summable (J : Slots r) :
    Summable (fun I => f I * Local.kernel L I J) :=
  (m.matrix a h hp hr).converges a b (kernel_cost (r := r) a h hp) J

include n hq

theorem leg_sum (i u : Slot) : Summable (fun t => L i t * L' t u) := by
  have z := n.summable a h hq (r := 1) (by decide)
    (m.tensor a h hp (by decide : 0 < 1) (fun _ => i)) (fun _ => u)
  have s : Function.Injective (fun t : Slot => fun _ : Fin 1 => t) :=
    fun _ _ e => congrFun e 0
  simpa only [Function.comp_def,Local.kernel,Fin.prod_univ_one] using z.comp_injective s

include b hr in
theorem compose :
    slotAction L' (slotAction L f) = slotAction (rowCompose L L') f := by
  funext J
  have e := (m.matrix a h hp hr).contract a (kernel_cost (r := r) a h hp)
    (n.matrix a h hq hr) b (kernel_cost (r := r) a h hq) J
  refine e.trans (tsum_congr fun i => ?_)
  rw [(compose_kernel (m.leg_sum a h hp n hq) i J).tsum_eq]

end SlotRows

end KSVacuum.Haar.Forest.Rect.TreeChart.Series
