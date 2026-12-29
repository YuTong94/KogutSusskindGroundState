import KSVacuum.EllipticProfileFaces
import KSVacuum.EllipticProfileInverse

/-!
# Elimination of temporal profiles in the constrained action problem
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open MeasureTheory Filter LinearMap
open scoped InnerProductSpace ComplexConjugate
variable {k N r l : ℕ} [NeZero N] {Q U : Slice N} {c t R : ℝ} {i : Fin 3}
variable {T m : ℕ} [NeZero T] [NeZero m] {g f : AxisMap k}
variable {W : Fin T → Slice N} {Y : Fin T → Fields m} {P : Fin T → Routes g f m N}

abbrev TimedPaths (k : ℕ) (c : ℝ) (W : Fin T → Slice N) :=
  ∀ d, Timed k c (W d) (W (d-1))

abbrev Profiles (W : Fin T → Slice N) :=
  ∀ d, TimeProfile (component 2 N (W d).field)

def timedAction (A : TimedPaths k c W) := ∑ d, (A d).value

def reducePaths (A : TimedPaths k c W) : Paths k c W := fun d => (A d).reduce

def liftPaths (u : Profiles W) (A : Paths k c W) : TimedPaths k c W :=
  fun d => (u d).lift (A d)

def TimedLeast (P : Fin T → Routes g f m N) (Y : Fin T → Fields m)
    (A : TimedPaths k c W) :=
  connectedRead P W = Y ∧ ∀ (V : Fin T → Slice N) (D : TimedPaths k c V),
    connectedRead P V = Y → timedAction A ≤ timedAction D

theorem reduceAction (A : TimedPaths k c W) : totalAction (reducePaths A) = timedAction A := by
  simp only [totalAction,reducePaths,Timed.reduce_value,timedAction]

theorem liftAction (u : Profiles W) (A : Paths k c W) :
    timedAction (liftPaths u A) = totalAction A := by
  simp only [totalAction,liftPaths,TimeProfile.value,timedAction]

omit [NeZero m] in
theorem timed_iff (A : TimedPaths k c W) :
    TimedLeast P Y A ↔ ConnectedLeast P Y (reducePaths A) := by
  constructor
  · intro q
    refine ⟨q.1,fun V D hv => ?_⟩
    rw [reduceAction,← liftAction (fun _ => TimeProfile.flat _)]
    exact q.2 V _ hv
  intro q
  refine ⟨q.1,fun V D hv => ?_⟩
  rw [← reduceAction,← reduceAction D]
  exact q.2 V _ hv

omit [NeZero m] in
theorem ConnectedLeast.profiles {A : Paths k c W} (q : ConnectedLeast P Y A)
    (u : Profiles W) : TimedLeast P Y (liftPaths u A) := by
  rw [timed_iff,show reducePaths (liftPaths u A) = A from funext fun d =>
    (u d).recover _]
  exact q

variable {B γ C : ℝ} {h : g.Regular m N} {h' : f.Regular m N}
  {hc : 0 < c} {e : scale c ≤ B}

theorem PositiveCells.profiles (a : PositiveCells h h' hc e γ C)
    (Y : Fin T → Fields m) (P : Fin T → Routes g f m N) :
    ∃ (S : Fin T → Slice N), ∀ (u : Profiles S), ∃ (A : TimedPaths k c S),
      (∀ d, (A d).profile = u d) ∧ TimedLeast P Y A := by
  obtain ⟨S,A,q⟩ := a.exists_minimum T Y P
  exact ⟨S,fun u => ⟨_,fun d => rfl,q.profiles u⟩⟩

theorem PositiveCells.timed_integral (a : PositiveCells h h' hc e γ C)
    {A : TimedPaths k c W} (q : TimedLeast P Y A) :
    (∑ t, ∑ x, assignedValue h h' hc e Y x t = timedAction A) ∧
    ∀ x d, assignedValue h h' hc e Y x (-d) = (A d).localValue (cellSites g f N x) := by
  obtain ⟨b,r⟩ := a.local_integral T Y P W _ ((timed_iff A).mp q)
  exact ⟨b.trans (reduceAction A),fun x d => (r x d).trans ((A d).reduce_local _)⟩

end KSVacuum.Uneven.Slab.Elliptic
