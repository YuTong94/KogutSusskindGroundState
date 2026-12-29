import KSVacuum.VarianceSymmetryMeshes

/-!
# Actual repeated rectangular meshes with unchanged knot sequences
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Uneven
variable {k N M T n m l N' M' T' n' m' l' : ℕ}
variable {P : Mesh k N M T n m l} {Q : Mesh k N' M' T' n' m' l'}

theorem repeat_period {g : AxisMap k} (p : g.Repeats n N) (r : ℕ) :
    g.Repeats (n*r) (N*r) := by
  induction r with
  | zero =>
    constructor <;> simp
  | succ r t =>
    constructor
    · intro j
      rw [Nat.mul_succ,Nat.mul_succ,Nat.cast_add,Nat.cast_add,← add_assoc,p.knot,t.knot,add_assoc]
    intro j a
    rw [Nat.mul_succ,Nat.mul_succ,Nat.cast_add,Nat.cast_add,← add_assoc,p.sample,t.sample,add_assoc]

def copiedAxis (a : Partition k N n) (r : ℕ) : Partition k (N*r) (n*r) where
  axis := a.axis
  periodic := repeat_period a.periodic r
  short := a.short
  even := dvd_mul_of_dvd_left a.even r
  large := a.large

variable (P : Mesh k N M T n m l)

def replicated (r : ℕ) : Mesh k (N*r) (M*r) (T*r) (n*r) (m*r) (l*r) :=
  ⟨copiedAxis P.east r,copiedAxis P.north r,copiedAxis P.time r⟩

theorem replicated_tiling (r : ℕ) : MeshTiling P (P.replicated r) :=
  ⟨⟨dvd_mul_right ..,dvd_mul_right ..,dvd_mul_right ..⟩,
    ⟨dvd_mul_right ..,dvd_mul_right ..,dvd_mul_right ..⟩,rfl,rfl,rfl⟩

theorem replicated_nested {r s : ℕ} (h : r ∣ s) : MeshTiling (P.replicated r) (P.replicated s) :=
  ⟨⟨Nat.mul_dvd_mul_left _ h,Nat.mul_dvd_mul_left _ h,Nat.mul_dvd_mul_left _ h⟩,
    ⟨Nat.mul_dvd_mul_left _ h,Nat.mul_dvd_mul_left _ h,Nat.mul_dvd_mul_left _ h⟩,rfl,rfl,rfl⟩

end KSVacuum.Haar.Forest.Rect.Mesh
