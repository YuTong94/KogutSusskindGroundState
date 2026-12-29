import KSVacuum.MicroLocalReach
import KSVacuum.MicroLocalDomain

/-!
# Exact agreement of the initial, terminal and face data in a neighborhood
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
variable {x y v w : Input N M}

structure Agree (a : SpatialSite N M) (n : ℕ) (x y : Input N M) : Prop where
  left : ∀ e : SpatialEdge N M, NearSite a n e.1 → x.1 e = y.1 e
  right : ∀ e : SpatialEdge N M, NearSite a n e.1 → x.2.1 e = y.2.1 e
  face : ∀ b, NearSite a n b → x.2.2 b = y.2.2 b

theorem Agree.restrict (p : Agree a n x y) (u : NearSite a m b) {k : ℕ}
    (t : m+k ≤ n) : Agree b k x y :=
  ⟨fun e h => p.left e ((u.trans h).mono t),fun e h => p.right e ((u.trans h).mono t),
    fun i h => p.face i ((u.trans h).mono t)⟩

theorem Agree.mono (p : Agree a n x y) (u : m ≤ n) : Agree a m x y :=
  p.restrict (NearSite.refl a 0) (by simpa)

theorem Agree.line (p : Agree a n x y) (d : Agree a n v w) (z : ℂ) :
    Agree a n (x+z • v) (y+z • w) := by
  constructor
  · intro e h
    simp only [Prod.fst_add,Prod.smul_fst,Pi.add_apply,Pi.smul_apply,p.left e h,d.left e h]
  · intro e h
    simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,Pi.add_apply,
      Pi.smul_apply,p.right e h,d.right e h]
  intro i h
  simp only [Prod.snd_add,Prod.smul_snd,Pi.add_apply,Pi.smul_apply,p.face i h,d.face i h]

theorem Agree.basis [NeZero N] [NeZero M] (p : Agree a n x y)
    (e : SpatialEdge N M) (i : Fin 3) :
    Agree a n (basisC e i x) (basisC e i y) := by
  refine ⟨fun _ _ => rfl,?_,fun _ _ => rfl⟩
  intro j h
  by_cases u : j = e
  · subst j
    simp only [basisC,p.right e h]
  simp only [basisC,ite_eq_right u]

theorem avoid_basis [NeZero N] [NeZero M] {e : SpatialEdge N M}
    (h : ¬NearSite a n e.1) (i : Fin 3) (x : Input N M) :
    Agree a n (basisC e i x) 0 := by
  refine ⟨fun _ _ => rfl,?_,fun _ _ => rfl⟩
  intro j hj
  have u : j ≠ e := by rintro rfl; contradiction
  simp [basisC,u]

end KSVacuum.Physical.MicroEuler.Locality
