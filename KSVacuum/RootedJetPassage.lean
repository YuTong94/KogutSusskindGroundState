import KSVacuum.RootedJetTransfer
import KSVacuum.RootedJetLimit

/-!
# Passing the diagonal and the triangular identity through growing periods
-/

noncomputable section
open Filter Topology Finset Real
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.TreeChart.Series

open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow
variable {j r : ℕ} {α C B p : ℝ} {x v : Energy.Lattice}
  {L : Slot → Slot → ℝ} {f : Slots r → ℝ}
variable (a : 0 < α) (h : 0 ≤ C) (hr : 0 < r)
  {F G : Coefficient r} {D : ℝ} (b : Controlled F α B)
namespace CoverTransfer
variable {I : Type} {u : Filter I} {T : CoverTransfer} {S : I → CoverTransfer}

structure RowLimit (u : Filter I) (S : I → CoverTransfer) (T : CoverTransfer) (C : ℝ) : Prop where
  scale : ∀ᶠ i in u, (S i).pitch = T.pitch
  cells : ∀ v, ∀ᶠ i in u, (S i).children v = T.children v
  growth : ∀ x, ∀ᶠ i in u, QuadraticGrowth C x ((S i).row x)
  limit : ∀ x e q, Tendsto (fun i => (S i).row x e q) u (𝓝 (T.row x e q))

variable (y : RowLimit u S T C)
include a h b y

theorem RowLimit.diagonal (j : ℕ) (v : Energy.Lattice) (q : Slots r) :
    Tendsto (fun i => (S i).diagonal j F v q) u (𝓝 (T.diagonal j F v q)) := by
  have e (x : Energy.Lattice) := slotAction_limit a h (within_budget.mp b x)
    (R := fun i => (S i).row x) (y.limit x) (y.growth x) q
  refine ((tendsto_finsetSum (T.children v) (fun x _ => e x)).const_mul
    (T.pitch / T.pitch^j)).congr' ?_
  filter_upwards [y.scale,y.cells v] with i n m
  rw [CoverTransfer.diagonal,n,m]

theorem RowLimit.recurrence [u.NeBot] (j : ℕ) {H K : Coefficient r} {V W : I → Coefficient r}
    (e : ∀ᶠ i in u, V i = (S i).diagonal j F + W i)
    (p : ∀ v q, Tendsto (fun i => V i v q) u (𝓝 (H v q)))
    (z : ∀ v q, Tendsto (fun i => W i v q) u (𝓝 (K v q))) :
    H = T.diagonal j F + K := by
  funext v q
  refine tendsto_nhds_unique_of_eventuallyEq (p v q) ((y.diagonal a h b j v q).add (z v q)) ?_
  filter_upwards [e] with i hi
  rw [hi]
  rfl

end CoverTransfer

end KSVacuum.Haar.Forest.Rect.TreeChart.Series
