import KSVacuum.RectFamilyInverse

/-!
# Recovery of the identity from zero free variables at the trivial parent
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect

open Atlas
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {z : E}

variable {k n m l r N M T : ℕ}
variable (P : Mesh k N M T n m l) (x : Vert N M T) (i : Fin 3) (a b d : ℤ)
  (v : Vert n m l) (p : Port)
open StarBlock Atlas.ArrayChart
namespace Mesh
variable [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]
variable {B : E → Edge n m l → GroupQ} (hb : ∀ e, FamilyAt z (fun t => B t e))
  {y : E → P.Residual → Color} (hy : ∀ e, ContDiffAt ℝ ω (fun t => y t e) z)
  (s : P.Star) (j : Fin 6) (q : Sample k) (w : Window k)

omit [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T] in
theorem trivial (N M T : ℕ) : Curvature (1 : Edge N M T → GroupQ) 0 :=
  ⟨le_rfl,fun _ _ _ => by simp⟩

omit [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T] in
theorem reference_one : P.reference 1 = 1 := by
  funext e
  simp [reference]

theorem block_one : P.block 1 = 1 := by
  funext e
  have a := P.output_close (trivial N M T) e
  rw [← P.reference_one] at a
  rw [P.coarse_reference e.2 e.1] at a
  rw [P.reference_one] at a
  exact dist_le_zero.mp (by simpa [areaBound] using a)

theorem internal_one : (P.separate (1 : Edge N M T → GroupQ)).1 = 1 := by
  rw [separate_eq]
  have g (x) : P.forest.gauge (P.routing.oriented (1 : Edge N M T → GroupQ)) x = 1 := by
    induction x using (measure P.forest.d).wf.induction with
    | h x ih =>
      by_cases q : P.forest.d x = 0
      · exact P.forest.at_root _ _ q
      let i : P.Internal := ⟨x,q⟩
      rw [P.forest.at_step _ i,ih _ (P.forest.drop x q)]
      simp [Routing.oriented]
  funext i
  exact g _

theorem inverse_one :
    P.inverseData P.origin 1 = (1,1,0) := by
  simp only [inverseData,block_one,internal_one]
  have h : read (P.origin 1) (P.separate (1 : Edge N M T → GroupQ)).2.2 = 0 := by
    funext e
    simp [ArrayChart.read,origin,reference_one]
  rw [h]

theorem fields_one : P.fields w 1 0 = 1 := by
  have h := (P.all_regular w ((trivial N M T).mono w.child_pos.le)).2
  rw [P.inverse_one] at h
  exact h

theorem trivial_mem : ((1,0) : (Edge n m l → GroupQ) × (P.Residual → Color)) ∈ P.domain w := by
  have h := (P.all_regular w ((trivial N M T).mono w.child_pos.le)).1
  rw [P.inverse_one] at h
  exact h

end Mesh

end KSVacuum.Haar.Forest.Rect
