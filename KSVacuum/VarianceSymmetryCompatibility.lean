import KSVacuum.VarianceSymmetryReplica
import KSVacuum.VarianceSymmetryMultiplicity

/-!
# Common periods, matching replicas and the multiplicity of physical cells
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

variable {k N M T n m l N' M' T' n' m' l' : ℕ}
variable {P : Mesh k N M T n m l} {Q : Mesh k N' M' T' n' m' l'}

namespace MeshTiling
variable (h : MeshTiling P Q)

variable {N'' M'' T'' n'' m'' l'' : ℕ}
    {R : Mesh k N'' M'' T'' n'' m'' l''}

include h in
theorem trans (t : MeshTiling Q R) : MeshTiling P R :=
  ⟨⟨h.parent.east.trans t.parent.east,h.parent.north.trans t.parent.north,
      h.parent.time.trans t.parent.time⟩,
    ⟨h.child.east.trans t.child.east,h.child.north.trans t.child.north,h.child.time.trans t.child.time⟩,
    t.east.trans h.east,t.north.trans h.north,t.time.trans h.time⟩

include h in
theorem aligned (i : ℕ) : MeshTiling (P.replica i) (Q.replica i) :=
  ⟨⟨mul_dvd_mul h.parent.east (dvd_refl _),mul_dvd_mul h.parent.north (dvd_refl _),
      mul_dvd_mul h.parent.time (dvd_refl _)⟩,
    ⟨mul_dvd_mul h.child.east (dvd_refl _),mul_dvd_mul h.child.north (dvd_refl _),
      mul_dvd_mul h.child.time (dvd_refl _)⟩,h.east,h.north,h.time⟩

variable [NeZero n] [NeZero m] [NeZero l] [NeZero n'] [NeZero m'] [NeZero l']

theorem parent_sum (f : Vert n m l → ℝ) :
    ∑ v, f (h.parent.vertex v) = h.degree * ∑ v, f v :=
  h.sum_along h.parent.vertex id id (fun _ => rfl) (fun a _ => a)
    (fun _ v e => ⟨v,rfl,e.symm⟩) f

theorem degree_parent :
    (Fintype.card (Vert n' m' l') : ℝ) = h.degree * Fintype.card (Vert n m l) := by
  simpa using h.parent_sum (fun _ => 1)

theorem degree_time {a : Mesh k N' M' T' n m l'} (c : MeshTiling P a) :
    (l' : ℝ) = c.degree * l := by
  have v := c.degree_parent
  simp only [Vert,Fintype.card_prod,ZMod.card,Nat.cast_mul] at v
  apply mul_left_cancel₀ (show (n : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr (NeZero.ne n))
  apply mul_left_cancel₀ (show (m : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr (NeZero.ne m))
  convert v using 1 <;> ring

variable [NeZero N] [NeZero M] [NeZero T] [NeZero N'] [NeZero M'] [NeZero T']

theorem degree_scalar :
    (Fintype.card Q.Scalar : ℝ) = h.degree * Fintype.card P.Scalar := by
  simpa using h.scalar_sum (fun _ => 1)

end MeshTiling

end KSVacuum.Haar.Forest.Rect.Mesh
