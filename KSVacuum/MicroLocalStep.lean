import KSVacuum.MicroLocalSplit

/-!
# One iteration can see only the adjacent plaquettes
-/

noncomputable section
open Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler.Locality

open scoped Quaternion RealInnerProductSpace
open PW.Micro
variable {N M : ℕ} [NeZero N] [NeZero M]
open Finset Haar
variable {x y : Input N M} {r k l q C : ℝ}
variable {v w : Path N M} {a : SpatialSite N M} {m n : ℕ}

def SameLines (a : SpatialSite N M) (n : ℕ) (v w : Path N M) :=
  ∀ e : SpatialEdge N M, NearSite a n e.1 → split v e = split w e

theorem Agree.step (b : Agree a (n+1) x y) (d : SameLines a (n+1) v w) :
    SameLines a n (iteration x v) (iteration y w) := by
  have p : SameLines a (n+1) (position x.1 v) (position y.1 w) := by
    intro j h
    rw [split_position,split_position,b.left j h,d j h]
  intro e h
  let c := e.1-spatialStep e.2.other
  have k : NearSite a (n+1) c := h.minus _
  have u : NearSite a (n+1) (c + spatialStep e.2) := h.corner _ _
  have t : staple x.2.2 (split (position x.1 v)) e =
      staple y.2.2 (split (position y.1 w)) e := by
    change x.2.2 e.1 • forward _ _ _ + x.2.2 c • backward _ _ _ =
      y.2.2 e.1 • forward _ _ _ + y.2.2 c • backward _ _ _
    rw [b.face _ h.succ,b.face _ k,forward,forward,backward,backward,
      p (e.1,e.2.other) h.succ,p (e.1 + spatialStep e.2.other,e.2) (h.plus _),
      p (e.1 + spatialStep e.2,e.2.other) (h.plus _),p (c,e.2.other) k,
      p (c,e.2) k,p (c + spatialStep e.2,e.2.other) u]
  rw [split_iteration,split_iteration,b.left e h.succ,b.right e h.succ,
    acceleration,acceleration,t,p e h.succ,d e h.succ]

attribute [local irreducible] iteration

def approx (x : Input N M) (n : ℕ) := (iteration x)^[n] 0

theorem Agree.approx (b : Agree a (m+n) x y) :
    SameLines a m (Locality.approx x n) (Locality.approx y n) := by
  induction n generalizing m with
  | zero =>
    simp only [Locality.approx,Function.iterate_zero_apply]
    exact fun _ _ => rfl
  | succ n ih =>
    have d := ih (m := m+1) (by rwa [show m+1+n = m+(n+1) by omega])
    rw [Locality.approx,Locality.approx,Function.iterate_succ_apply',
      Function.iterate_succ_apply']
    exact (b.mono (show m+1 ≤ m+(n+1) by omega)).step d

end KSVacuum.Physical.MicroEuler.Locality
