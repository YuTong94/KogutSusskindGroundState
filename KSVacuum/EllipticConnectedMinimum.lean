import KSVacuum.EllipticConnectedRead

/-!
# Equivalence of minimum problems after adding the outgoing connectors
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open scoped InnerProductSpace ComplexConjugate
open LinearMap
variable {k m N : ℕ} [NeZero m] [NeZero N] {g f : AxisMap k}
variable {D : ℂ} {B c t α H : ℝ} (h : g.Regular m N) (p' : f.Regular m N)
  (a : Parameters D c t B)
variable {T : ℕ} {i j : Link m}
variable {β : ℝ} {z : Site N}
variable (hc : 0 < c) (e : scale c ≤ B)
variable [NeZero T]
variable {S W : Fin T → Slice N} (Y : Fin T → Fields m)
variable {v w : Nodes N}
variable (P : Fin T → Routes g f m N) (u : Fin T → Nodes N)

theorem SameCurvature.symm (a : SameCurvature k c W S) : SameCurvature k c S W := by
  intro d t ht
  obtain ⟨b,r,v⟩ := a d t ht
  exact ⟨b.symm,r.symm,v.symm⟩

theorem SameCurvature.trans {V : Fin T → Slice N} (a : SameCurvature k c W S)
    (b : SameCurvature k c S V) : SameCurvature k c W V := by
  intro d t ht
  obtain ⟨b₁,r₁,v₁⟩ := a d t ht
  obtain ⟨b₂,r₂,v₂⟩ := b d t ht
  exact ⟨b₁.trans b₂,r₁.trans r₂,v₁.trans v₂⟩

theorem SameCurvature.total (a : SameCurvature k c W S) : energy k c W = energy k c S :=
  sum_congr rfl fun d _ => a.local_energy univ d

theorem exact_same (hc : 0 < c) (S : Fin T → Slice N) :
    SameCurvature k c (S+exactSlices k u) S :=
  same_of_zero hc (by rw [add_sub_cancel_left,exact_energy])

theorem exact_total (hc : 0 < c) (S : Fin T → Slice N) :
    energy k c (S+exactSlices k u) = energy k c S := (exact_same u hc S).total

def ConnectedLeast (P : Fin T → Routes g f m N) (Y : Fin T → Fields m) (A : Paths k c W) :=
  connectedRead P W = Y ∧ ∀ (V : Fin T → Slice N) (D : Paths k c V),
    connectedRead P V = Y → totalAction A ≤ totalAction D

variable {A : Paths k c W}

include h p' hc in
theorem least_connected (q : Minimizes g f c Y S) :
    ConnectedLeast P Y (arcs k c (S+exactSlices k (toConnected P S))) := by
  refine ⟨(connected_feasible h p' P S).trans q.1,fun W A v => ?_⟩
  have b := q.2 _ ((middle_feasible h p' P W).trans v)
  rw [exact_total _ hc] at b
  rw [arcs_action,exact_total _ hc]
  exact b.trans (action_lower hc A)

omit [NeZero m] in
theorem ConnectedLeast.equal (hc : 0 < c) (q : ConnectedLeast P Y A) :
    totalAction A = energy k c W :=
  le_antisymm ((q.2 W (arcs k c W) q.1).trans_eq (arcs_action ..)) (action_lower hc _)

include h p' hc in
theorem ConnectedLeast.middle (q : ConnectedLeast P Y A) :
    Minimizes g f c Y (W+exactSlices k (toMiddle P W)) := by
  refine ⟨(middle_feasible h p' P W).trans q.1,fun S r => ?_⟩
  have b := q.2 _ (arcs k c _) ((connected_feasible h p' P S).trans r)
  rw [q.equal Y P hc,arcs_action,exact_total _ hc] at b
  rw [exact_total _ hc]
  exact b

theorem connected_least :
    ConnectedLeast P Y (arcs k c (lifted h p' hc e Y +
      exactSlices k (toConnected P (lifted h p' hc e Y)))) :=
  least_connected h p' hc Y P (lifted_minimizes h p' hc e Y)

theorem connected_unique (q : ConnectedLeast P Y A) :
    SameCurvature k c W (lifted h p' hc e Y) :=
  (exact_same (toMiddle P W) hc W).symm.trans
    (lifted_unique h p' hc e Y (q.middle h p' hc Y P))

include h p' hc in
theorem ConnectedLeast.plain (q : ConnectedLeast P Y A) :
    LeastAction g f (reads g f m W) A := by
  refine ⟨rfl,fun V D v => ?_⟩
  have a := q.middle h p' hc Y P
  have b := a.2 (V + exactSlices k (toMiddle P W)) (by
    rw [reads_add,v,← reads_add]
    exact a.1)
  rw [exact_total _ hc,exact_total _ hc] at b
  rw [q.equal Y P hc]
  exact b.trans (action_lower hc D)

end KSVacuum.Uneven.Slab.Elliptic
