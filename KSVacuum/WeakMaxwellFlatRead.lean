import KSVacuum.WeakMaxwellRead

/-!
# Exact ordinary-torus specialization of the lifted block map
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.TreeChart.Twisted

open Oscillator.Colour
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow
variable {k N M T n m l : ℕ}
open Multiplicative
variable (A : Edge N M T → ℍ) (u : Energy.Lattice) (i : Fin 3)

theorem flat_ray (d : ℕ) :
    (ray (periodize A) u i d).sum = (segment (linear A) (project N M T u) i d).toAdd := by
  induction d generalizing u with
  | zero => rfl
  | succ d ih =>
    rw [ray,List.sum_cons,segment,toAdd_mul,ih,hop_project,shift_one]
    rfl

theorem flat_signed (d : ℤ) :
    (signedRay (periodize A) u i d).sum = (walk (linear A) (project N M T u) i d).toAdd := by
  cases d with
  | ofNat d => exact flat_ray A u i d
  | negSucc d =>
    rw [signedRay,walk,reverse_sum,flat_ray,hop_project,toAdd_inv]

theorem flat_spur (a b : ℤ) :
    spur (periodize A) u a b = (connector (linear A) (project N M T u) a b).toAdd := by
  rw [spur,flat_signed,flat_signed,hop_project,connector,toAdd_mul]

theorem flat_bypass (a b d : ℤ) :
    bypass (periodize A) u i a b d =
      (detour (linear A) (project N M T u) i a b d).toAdd := by
  simp only [bypass,flat_signed,flat_spur,hop_project,detour,offsetAt,toAdd_mul,toAdd_inv,
    sub_eq_add_neg]

variable (P : Mesh k N M T n m l)
variable [NeZero n] [NeZero m] [NeZero l]

theorem blockOrigin_project :
    project N M T (blockOrigin P u) = P.anchor (project n m l u) := by
  simp only [project,blockOrigin,Mesh.anchor,Partition.base_cast]

theorem blockSpan_project :
    blockSpan P u i = P.span (project n m l u) i := by
  simp only [blockSpan,project,Mesh.span,Partition.length_cast]

theorem flat_read : readCover P (periodize A) = periodize (Linearized.read P A) := by
  funext e
  simp only [readCover,flat_bypass,blockOrigin_project,blockSpan_project,periodize,
    Linearized.read]
  rfl

end KSVacuum.Haar.Forest.Rect.TreeChart.Twisted
