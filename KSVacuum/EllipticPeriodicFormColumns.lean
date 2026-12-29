import KSVacuum.EllipticPeriodicFormData

/-!
# Simultaneous response columns and their multipliers
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open MeasureTheory Filter LinearMap
open scoped InnerProductSpace ComplexConjugate Topology
variable {n b d k N m L : ℕ} {i j : ℤ}
namespace PeriodicGrid

open Exhaustion
open Fin.CommRing
variable {T M l : ℕ} [NeZero N] [NeZero T]
  {B c α R t H : ℝ} {a : Fin 3} {S : Fin T → Slice N} {P Q U V : Slice N}
open Exhaustion.Energy
variable [NeZero M] [NeZero L] (h : N ∣ L) (q : M ∣ L)
variable {X Y : VectorField (Rect T N M) 2} {g f : AxisMap k}
variable {h : N ∣ L} {q : M ∣ L} {A : RectPath h q k c Y}
  [NeZero m] [NeZero l] {W : VectorField (Rect T m l) 2}
namespace Forms

structure Columns (g f : AxisMap k) (T m l N M : ℕ) (c : ℝ) where
  field : Label T m l → VectorField (Rect T N M) 2
  multiplier : Label T m l → VectorField (Rect T m l) 2
  feasible : ∀ i, rectRead g f (field i) = target i.1 i.2
  equilibrium : ∀ i, Equilibrium g f c (field i) (multiplier i)

theorem exists_columns (fam : Family g f m l N M c B α) (hc : 0 < c) (T : ℕ) [NeZero T] :
    Nonempty (Columns g f T m l N M c) := by
  have t (i : Label T m l) :
      ∃ (Z : VectorField (Rect T N M) 2) (D : VectorField (Rect T m l) 2),
        rectRead g f Z = target i.1 i.2 ∧ Equilibrium g f c Z D := by
    obtain ⟨g',f',w,v,r,s,⟨p⟩⟩ := fam.sources i.2.1 i.2.2.1.val i.2.2.2.val
    have e := centered_equation (T := T) (N := N) (M := M) (m := m) (l := l) p hc
    refine ⟨_,_,?_,translated_equation w v hc e i.1.val⟩
    apply (centered_iff w v).mp
    rw [undo]
    exact (p.minimum r s hc).1
  choose Z W f e using t
  exact ⟨⟨Z,W,f,e⟩⟩

variable (D : Columns g f T m l N M c) (F : Data T m l)

def Columns.lift (D : Columns g f T m l N M c) (F : Data T m l) :=
  ∑ i, F i • D.field i

def Columns.force (D : Columns g f T m l N M c) (F : Data T m l) :=
  ∑ i, F i • D.multiplier i

omit [NeZero N] [NeZero M] in
theorem Columns.read : rectRead g f (D.lift F) = prescribed F := by
  change sampleMap g f (∑ i, F i • D.field i) = (Energy.onCover T m l) (outputMap F)
  conv_rhs => rw [← basis_sum F]
  rw [map_sum,map_sum,map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_smul,map_smul,map_smul]
  exact congrArg (F i • ·) ((D.feasible i).trans (target_one i).symm)

omit [NeZero T] [NeZero N] [NeZero M] in
theorem Columns.dual : Equilibrium g f c (D.lift F) (D.force F) := by
  intro Z U v
  change testMap Z (operatorMap (rectFrame T N M) k c (∑ i, F i • D.field i)) =
    -testMap U (∑ i, F i • D.multiplier i)
  rw [map_sum,map_sum,map_sum,← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [map_smul,map_smul,map_smul,← smul_neg]
  exact congrArg (F i • ·) (D.equilibrium i Z U v)

end Forms

end PeriodicGrid

end KSVacuum.Uneven.Slab.Elliptic
