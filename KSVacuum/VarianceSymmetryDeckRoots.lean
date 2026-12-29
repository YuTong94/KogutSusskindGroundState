import KSVacuum.VarianceSymmetryField
import KSVacuum.CoverKernelDeckEnergy
import KSVacuum.CoverKernelRaw
import KSVacuum.VarianceRootCells

/-!
# Deck translation of the rooted interaction, Haar and colour coordinates
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

variable {k N M T n m l N' M' T' n' m' l' : ℕ}
variable {P : Mesh k N M T n m l} {Q : Mesh k N' M' T' n' m' l'}

theorem MeshMorph.curvature (F : MeshMorph P Q) {V : Edge n m l → GroupQ} {δ : ℝ}
    (a : Curvature V δ) : Curvature (V ∘ F.top) δ := by
  refine ⟨a.nonneg,fun x i j => ?_⟩
  simp only [Function.comp_apply,MeshMorph.top,F.above_step]
  exact a.face _ _ _


namespace MeshTiling
variable (h : MeshTiling P Q)

variable [NeZero N] [NeZero M] [NeZero T] [NeZero n] [NeZero m] [NeZero l]
variable [NeZero N'] [NeZero M'] [NeZero T'] [NeZero n'] [NeZero m'] [NeZero l']

open Atlas TreeChart TreeChart.Series
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow
variable {d X Y : ℕ} {g f : Uneven.AxisMap d} {c B β γ α J A δ σ : ℝ}
    {D : Responses g f c} {G : Entries}
    (w : Window k) (V : Edge n' m' l' → GroupQ)

open Perturbed.Variance
variable (z : Vert n' m' l') (hz : h.parent.vertex z = 0)

def deckRaw : Equiv.Perm Q.RawRoot :=
  Equiv.sumCongr (Equiv.addRight (h.shift z))
    (Equiv.sumCongr (h.deckStar z hz) (h.deckResidual z hz))

def deckBulk : Equiv.Perm Q.BulkRoot :=
  Equiv.sumCongr (h.deckRaw z hz) (h.deckResidual z hz)

theorem deck_bulkCell (j : Q.BulkRoot) :
    Q.bulkCell (h.deckBulk z hz j) = Q.bulkCell j + z := by
  rcases j with (x | s | e) | e
  · change Q.bulkCell (.inl (.inl (x+h.shift z))) = _
    rw [Q.bulk_cell_child,Q.bulk_cell_child,h.shift_cell hz]
  · change Q.bulkCell (.inl (.inr (.inl (h.deckStar z hz s)))) = _
    rw [Q.bulk_cell_star,Q.bulk_cell_star]
    rfl
  · change Q.bulkCell (.inl (.inr (.inr (h.deckResidual z hz e)))) = _
    rw [Q.bulk_cell_haar,Q.bulk_cell_haar,h.deck_address hz]
  change Q.bulkCell (.inr (h.deckResidual z hz e)) = _
  rw [Q.bulk_cell_chart,Q.bulk_cell_chart,h.deck_address hz]

theorem translated_fields (x : Q.Scalar → ℝ) :
    Q.fields w (V ∘ (h.deckMorph z hz).top) (Q.bundle (x ∘ h.deck z hz)) =
      Q.fields w V (Q.bundle x) ∘ (h.deckMorph z hz).bottom :=
  (h.deckMorph z hz).field V (Q.bundle x) w

theorem deck_haar (x : Q.Scalar → ℝ) (i : Q.Star ⊕ Q.Residual) :
    Q.haarRoot w (V ∘ (h.deckMorph z hz).top) i (x ∘ h.deck z hz) =
      Q.haarRoot w V (Equiv.sumCongr (h.deckStar z hz) (h.deckResidual z hz) i) x := by
  cases i with
  | inl s => exact congrArg (Jets.starLog w) ((h.deckMorph z hz).parameters V (Q.bundle x) s)
  | inr i =>
    have e : Q.bundle (x ∘ h.deck z hz) i = Q.bundle x (h.deckResidual z hz i) := rfl
    exact congrArg Jets.singleLog e

theorem deck_rawTerm (g₁ : RepeatingLower N M T G) (j : Q.RawRoot) (i : ℕ)
    (x : Q.Scalar → ℝ) :
    Q.rawTerm w G (V ∘ (h.deckMorph z hz).top) j i (x ∘ h.deck z hz) =
      Q.rawTerm w G V (h.deckRaw z hz j) i x := by
  cases j with
  | inl y =>
    change _ = Q.rawTerm w G V (.inl (y+h.shift z)) i x
    by_cases t : i ≤ 3
    · simp only [Mesh.rawTerm,Sum.elim_inl,ite_eq_left t,interactionRoot,rootAction,h.translated_fields]
      exact sum_congr rfl fun d hd => h.child.evaluate_shift _ (h.shift z) (h.shift_zero hz)
        (g₁ _ (by rw [mem_Icc]; omega) d hd) y
    simp only [Mesh.rawTerm,Sum.elim_inl,ite_eq_right t]
  | inr y =>
    change _ = Q.rawTerm w G V
      (.inr (Equiv.sumCongr (h.deckStar z hz) (h.deckResidual z hz) y)) i x
    by_cases t : i = 0
    · simp only [Mesh.rawTerm,Sum.elim_inr,ite_eq_left t,h.deck_haar]
    simp only [Mesh.rawTerm,Sum.elim_inr,ite_eq_right t]

variable (q₁ : g.Repeats N X) (q₂ : f.Repeats M Y)
    (grid : CompleteGrid g f c B β) (hc : 0 < c) (g₀ : RepeatingClassical N M T G)
include q₁ q₂ grid hc g₀ in
theorem deck_classical (s : ℝ) (x : Q.Scalar → ℝ) :
    Q.classical w D G s (V ∘ (h.deckMorph z hz).top) (x ∘ h.deck z hz) =
      Q.classical w D G s V x := by
  simp only [Mesh.classical,Function.comp_apply,fiberEnergy,h.translated_fields]
  exact h.child.classicalEnergy_shift q₁ q₂ grid hc g₀ s _ _ (h.shift_zero hz)

end MeshTiling

end KSVacuum.Haar.Forest.Rect.Mesh
