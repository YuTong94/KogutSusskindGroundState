import KSVacuum.EllipticConnectedMinimum

/-!
# Connector independence at every intermediate face and in every assigned cell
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
variable {r l : ℕ} [NeZero l] (J : Readback r N l) {R : ℝ} {A : Paths k c W}
variable (P : Fin T → Routes g f m N)

theorem connected_local (q : ConnectedLeast P Y A) (x : Site m) (d : Fin T) :
    assignedValue h p' hc e Y x (-d) = (A d).localValue (cellSites g f N x) := by
  rw [assigned_value,(A d).local_equal hc (action_equal hc A (q.equal Y P hc) d)]
  exact ((connected_unique h p' hc e Y P q).local_energy _ d).symm

theorem connected_sum (q : ConnectedLeast P Y A) :
    ∑ t, ∑ x, assignedValue h p' hc e Y x t = totalAction A := by
  rw [assigned_sum,q.equal Y P hc,(connected_unique h p' hc e Y P q).total]

theorem connected_space (q : ConnectedLeast P Y A) (w : Level k r R)
    (d : Fin T) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (A d).spatialFace J t = J.spatialFace k c t (lifted h p' hc e Y d)
      (lifted h p' hc e Y (d-1)) := by
  rw [(q.plain h p' hc Y P).spatial_face J hc d ht]
  exact (connected_unique h p' hc e Y P q).spatial J w d ht

theorem connected_time (q : ConnectedLeast P Y A) (w : Level k r R)
    (d : Fin T) {a : Fin 3} (ha : a ≠ 2) (ht : 0 ≤ t) (hr : t+R ≤ 1) :
    (A d).temporalFace J R t a = J.temporalFace k c R t a (lifted h p' hc e Y d)
      (lifted h p' hc e Y (d-1)) := by
  rw [(q.plain h p' hc Y P).temporal_face J hc d ha w.radius ht hr]
  exact (connected_unique h p' hc e Y P q).temporal J w d ha ht hr

theorem connector_space_entry (s : Source T m) (q : ConnectedLeast P (singleSource s) A)
    (w : Level k r R) (ht : t ∈ Set.Icc (0:ℝ) 1) (j : Site l) :
    (A 0).spatialFace J t j = spaceEntry h p' hc e J j t s.1 s.2 := by
  have a := lifted_least h p' hc e (singleSource s)
  rw [connected_space h p' hc e _ J P q w 0 ht,← least_space h p' hc e _ J a w 0 ht]
  exact space_at_minimum h p' hc e J s a w ht j

theorem connector_time_entry (s : Source T m) (q : ConnectedLeast P (singleSource s) A)
    (w : Level k r R) {a : Fin 3} (ha : a ≠ 2) (ht : 0 ≤ t) (hr : t+R ≤ 1) (j : Site l) :
    (A 0).temporalFace J R t a j = timeEntry h p' hc e J j R t a s.1 s.2 := by
  have b := lifted_least h p' hc e (singleSource s)
  rw [connected_time h p' hc e _ J P q w 0 ha ht hr,
    ← least_time h p' hc e _ J b w 0 ha ht hr]
  exact time_at_minimum h p' hc e J s b w ha ht hr j

end KSVacuum.Uneven.Slab.Elliptic
