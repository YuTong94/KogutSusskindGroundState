import KSVacuum.EllipticPeriodicFormEstimate
import KSVacuum.EllipticPeriodicFormRows

/-!
# Uniform positive forms, trace bounds and actions for every rectangular time cycle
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

open scoped ComplexOrder

structure Positive (D : Columns g f T m l N M c) (h : N ∣ L) (q : M ∣ L) (γ C J : ℝ) : Prop where
  estimates : ∀ x d, (D.matrix h q x d).PosSemidef ∧ cellNorm x d γ (D.matrix h q x d) ≤ C
  gradient : ∀ (U : Rect T m l → ℂ) x d, (D.matrix h q x d).mulVec (gradients U) = 0
  trace : FaceBounds D h q J
  polarized : ∀ U F, (∑ d, ∑ x, evaluateForm (D.matrix h q x d) U F) =
    -(1/2:ℂ) * Energy.work (output U) (D.force F)
  attainment : ∀ (F : Data T m l) {u : Profiles (track h q k c (D.lift F))}
    (w : PeriodicProfiles h q u), Solves g f (prescribed F) (rectangularArc h q w)
  integrals : ∀ (F : Data T m l) {Y : VectorField (Rect T N M) 2} {A : RectPath h q k c Y},
    Solves g f (prescribed F) A → (∑ d, ∑ x, D.assigned h q F x d = A.value) ∧
    ∀ x d, D.assigned h q F x d = (A.path d).localValue (tile g f N M L x)
  connected : ∀ (F : Data T m l) (P : Routes g f T m l L)
    {u : Profiles (track h q k c (appended h q P (D.lift F)))}
    (w : PeriodicProfiles h q u), ConnectedSolves P (prescribed F) (rectangularArc h q w)
  connected_integrals : ∀ (F : Data T m l) {P : Routes g f T m l L}
    {Y : VectorField (Rect T N M) 2} {A : RectPath h q k c Y}, ConnectedSolves P (prescribed F) A →
      (∑ d, ∑ x, D.assigned h q F x d = A.value) ∧
      ∀ x d, D.assigned h q F x d = (A.path d).localValue (tile g f N M L x)

variable (fam : Family g f m l N M c B α) (hc : 0 < c) (e : scale c ≤ B) (u : Rate B α)
include fam hc e u

theorem Columns.positive (D : Columns g f T m l N M c) (h : N ∣ L) (q : M ∣ L) :
    Positive D h q (α/2/2/2) (normCost B α) (8192*B) where
  estimates x d := ⟨D.psd h q x d hc,D.cell_bound fam hc e u h q x d⟩
  gradient U := D.gradient fam.east.toRepeats fam.north.toRepeats U h q hc
  trace := D.trace fam hc e h q
  polarized U F := D.normalization h q U F hc
  attainment F _ w := D.solves F hc w
  integrals F _ _ r := ⟨D.total_action h q F hc r,fun x d => D.local_action h q x d F hc r⟩
  connected F P _ r := D.with_connectors fam.east.toRepeats fam.north.toRepeats hc F P r
  connected_integrals F _ _ _ r := D.connected_actions fam.east.toRepeats fam.north.toRepeats hc F r

def Bounds (g f : AxisMap k) (m l N M : ℕ) [NeZero m] [NeZero l] [NeZero N] [NeZero M]
    (c γ A C J : ℝ) :=
  AllRows g f m l N M c γ A ∧
  (∀ {L : ℕ} [NeZero L] (h : N ∣ L) (q : M ∣ L), ConnectedRows g f m l h q c γ A) ∧
  ∀ (T : ℕ) [NeZero T], Nonempty (Columns g f T m l N M c) ∧
    ∀ (D : Columns g f T m l N M c) {L : ℕ} [NeZero L] (h : N ∣ L) (q : M ∣ L),
      Positive D h q γ C J

theorem bounds : Bounds g f m l N M c (α/2/2/2) (cost29 B α) (normCost B α) (8192*B) :=
  ⟨fam.all_rows hc e u,fun h q => connected_rows fam.east.toRepeats fam.north.toRepeats hc
    (fam.rows hc e u h q),fun T _ => ⟨exists_columns fam hc T,fun D _ _ => D.positive fam hc e u⟩⟩

end Forms

end PeriodicGrid

end KSVacuum.Uneven.Slab.Elliptic
