import KSVacuum.RectFiberRegular

/-!
# Joint continuity in residual coordinates, reference links, and parent data on the regular set
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh

open StarBlock Atlas
variable {k n m l r N M T : ℕ}
variable (P : Mesh k N M T n m l) (s : P.Star) (j : Fin 6) (z : Sample k)
  (B : Edge n m l → GroupQ) (X : P.Slot → GroupQ) (Y : P.Star → Angles)
variable [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]
variable (R : P.Residual → GroupQ) (H : P.Internal → GroupQ)
variable (L : Patch k)

omit [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T] in
theorem target_cont : Continuous (P.target s j) := by
  unfold target outgoingValue
  dsimp only
  split
  · exact (continuous_apply _).inv
  exact continuous_apply _

theorem background_cont :
    Continuous (P.background (G := GroupQ)) := by
  apply continuous_pi
  intro e
  unfold background
  split
  · exact continuous_const
  split
  · exact continuous_const
  exact continuous_apply _

theorem tail_cont : Continuous (P.tail s j z) :=
  (P.word_cont (G := GroupQ) (shift z.1) (shift z.2) s.val (ports j)).comp P.background_cont

abbrev Data := (Edge n m l → GroupQ) × (P.Slot → GroupQ) × (P.Residual → GroupQ)

theorem coefficients_cont :
    Continuous (fun v : P.Data => P.coefficients v.1 v.2.1 v.2.2 s) := by
  apply continuous_pi
  intro j
  apply continuous_pi
  intro z
  have x : Continuous (fun v : P.Data => v.2.1 (s,ports (input j z))) :=
    (continuous_apply _).comp continuous_snd.fst
  have t : Continuous (fun v : P.Data => P.tail s j z v.2.2) :=
    (P.tail_cont s j z).comp continuous_snd.snd
  have b : Continuous (fun v : P.Data => (P.target s j v.1)⁻¹) :=
    ((P.target_cont s j).comp continuous_fst).inv
  unfold coefficients
  apply Continuous.comp (f := fun v : P.Data =>
    v.2.1 (s,ports (input j z)) * P.tail s j z v.2.2 * (P.target s j v.1)⁻¹)
    (g := reprQ)
  · exact continuous_subtypeVal
  exact (x.mul t).mul b

omit [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T] in
theorem perturbed_cont :
    Continuous (fun p : (P.Slot → GroupQ) × (P.Star → Angles) => P.perturbed p.1 p.2) := by
  unfold perturbed
  apply continuous_pi
  intro a
  have t : Continuous (fun p : (P.Slot → GroupQ) × (P.Star → Angles) => p.2 a.1) :=
    (continuous_apply _).comp continuous_snd
  have u : Continuous (fun p : (P.Slot → GroupQ) × (P.Star → Angles) => p.1 a) :=
    (continuous_apply _).comp continuous_fst
  exact (continuous_rotate.comp ((column (ports.symm a.2)).continuous.comp t)).mul u

theorem solves_cont (h : P.Nearby B X R L) :
    ContinuousAt (fun v : P.Data => P.solves v.1 v.2.1 v.2.2 L) (B,X,R) := by
  apply continuousAt_pi.mpr
  intro a
  exact (L.smooth _ (h a)).continuousAt.comp
    (f := fun v : P.Data => P.coefficients v.1 v.2.1 v.2.2 a)
    (x := (B,X,R)) (P.coefficients_cont a).continuousAt

theorem restored_cont (h : P.Nearby B X R L) :
    ContinuousAt (fun v : P.Data => P.restored v.1 v.2.1 v.2.2 L) (B,X,R) :=
  P.perturbed_cont.continuousAt.comp
    (f := fun v : P.Data => (v.2.1,P.solves v.1 v.2.1 v.2.2 L))
    (continuousAt_snd.fst.prodMk (P.solves_cont B X R L h))

end KSVacuum.Haar.Forest.Rect.Mesh
