import KSVacuum.EllipticSplitIndividual

/-!
# Cell normalization for arbitrary minimizing cyclic subdivisions
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open MeasureTheory Filter LinearMap
open scoped InnerProductSpace ComplexConjugate
variable {k N r l : ℕ} [NeZero N] {Q U : Slice N} {c t R : ℝ} {i : Fin 3}
variable {p : ℕ} {Z : Finset (Site N)}

namespace SplitTime
variable (w : Level k r (p:ℝ)⁻¹)

variable {T : ℕ} [NeZero T] {W : Fin T → Slice N}
  {m : ℕ} [NeZero m] {g f : AxisMap k} {Y : Fin T → Fields m} {P : Fin T → Routes g f m N}
variable {B : ℝ} (h : g.Regular m N) (h' : f.Regular m N) (hc : 0 < c) (e : scale c ≤ B)
  {A : Chain r p c W}

theorem attained (Y : Fin T → Fields m) (P : Fin T → Routes g f m N) :
    let W := lifted h h' hc e Y
    (Chain.canonical w c (W + exactSlices k (toConnected P W))).Least P Y := by
  let W := lifted h h' hc e Y
  let V := W + exactSlices k (toConnected P W)
  exact ((Chain.canonical w c V).least_iff w hc).mpr
    ⟨connected_least h h' hc e Y P,((Chain.canonical w c V).optimal w hc).mp
      (Chain.canonical_value w c V)⟩

namespace Chain

include w h h' hc e in
theorem Least.cell (q : A.Least P Y) (x : Site m) (d : Fin T) :
    assignedValue h h' hc e Y x (-d) = p * (A.trial d).localValue p (cellSites g f N x) := by
  obtain ⟨b,a⟩ := (A.least_iff w hc).mp q
  rw [assigned_value,← (connected_unique h h' hc e Y P b).local_energy _ d]
  exact (A.trial d).local_minimum w hc (a d) _

include w h h' hc e in
theorem Least.total (q : A.Least P Y) :
    ∑ t, ∑ x, assignedValue h h' hc e Y x t = p * A.value := by
  obtain ⟨b,a⟩ := (A.least_iff w hc).mp q
  rw [connected_sum h h' hc e Y P b,arcs_action,(A.optimal w hc).mpr a,← mul_assoc,
    mul_inv_cancel₀ (by exact_mod_cast (count w).ne'),one_mul]

include w h h' hc e in
theorem Least.group (q : A.Least P Y) {l : ℕ} [NeZero l]
    (u v : AxisMap r) (children : Finset (Site l)) (x : Site m) (d : Fin T)
    (nested : cellSites g f N x = cellUnion u v N children) :
    assignedValue h h' hc e Y x (-d) =
      p * ∑ j ∈ range p, ∑ y ∈ children, ((A.trial d).path j).localValue (cellSites u v N y) := by
  rw [q.cell w h h' hc e,nested,(A.trial d).child_group hc (((A.least_iff w hc).mp q).2 d)]

end Chain

end SplitTime

end KSVacuum.Uneven.Slab.Elliptic
