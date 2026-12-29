import KSVacuum.MicroEulerStaple

/-!
# Finite propagation neighborhoods for the magnetic staples
-/

noncomputable section
open Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler.Locality

open scoped Quaternion RealInnerProductSpace
open PW.Micro
variable {N M : ℕ}
open Finset
variable {a b c : SpatialSite N M} {m n : ℕ}

def shift (N M : ℕ) (i : Option Axis) : SpatialSite N M :=
  i.elim 0 spatialStep

def NearSite (a : SpatialSite N M) : ℕ → SpatialSite N M → Prop
  | 0, b => a = b
  | n+1, b => ∃ i j, NearSite a n (b - shift N M i + shift N M j)

theorem NearSite.refl (a : SpatialSite N M) (n : ℕ) : NearSite a n a := by
  induction n with
  | zero => rfl
  | succ n ih => exact ⟨none,none,by simpa [shift] using ih⟩

theorem NearSite.step (u : NearSite a n b) (i j : Option Axis) :
    NearSite a (n+1) (b+shift N M i-shift N M j) := by
  refine ⟨i,j,?_⟩
  rwa [show b + shift N M i - shift N M j - shift N M i + shift N M j = b by abel]

theorem NearSite.succ (u : NearSite a n b) : NearSite a (n+1) b :=
  ⟨none,none,by simpa [shift] using u⟩

theorem NearSite.mono (u : NearSite a n b) (v : n ≤ m) : NearSite a m b := by
  induction v with
  | refl => exact u
  | step _ ih => exact ih.succ

theorem NearSite.trans (u : NearSite a n b) (v : NearSite b m c) :
    NearSite a (n+m) c := by
  induction m generalizing c with
  | zero =>
    change b = c at v
    rwa [← v]
  | succ m ih =>
    obtain ⟨i,j,h⟩ := v
    exact ⟨i,j,ih h⟩

theorem NearSite.symm (u : NearSite a n b) : NearSite b n a := by
  induction n generalizing b with
  | zero => exact Eq.symm u
  | succ n ih =>
    obtain ⟨i,j,h⟩ := u
    have t : NearSite b 1 (b - shift N M i + shift N M j) := by
      refine ⟨j,i,?_⟩
      change b = _
      abel
    rw [Nat.add_comm]
    exact t.trans (ih h)

theorem NearSite.plus (u : NearSite a n b) (i : Axis) :
    NearSite a (n+1) (b + spatialStep i) := by
  simpa [shift] using u.step (some i) none

theorem NearSite.minus (u : NearSite a n b) (i : Axis) :
    NearSite a (n+1) (b - spatialStep i) := by
  simpa [shift] using u.step none (some i)

theorem NearSite.corner (u : NearSite a n b) (i j : Axis) :
    NearSite a (n+1) (b - spatialStep i + spatialStep j) := by
  rw [sub_add_eq_add_sub]
  exact u.step (some j) (some i)

end KSVacuum.Physical.MicroEuler.Locality
