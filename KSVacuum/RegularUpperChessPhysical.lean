import KSVacuum.RegularUpperChessBoard
import KSVacuum.RegularUpperChessCounts
import KSVacuum.RegularUpperChessEvent

/-!
# Equal tilings, selected failures and an exceptional block under the physical probability
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Physical.PW.Micro
namespace MicroSlice.Tile

variable {a b c N M T : ℕ}

variable {m n l : ℕ} [NeZero N] [NeZero M] [NeZero T] [NeZero m] [NeZero n] [NeZero l]
  (X : Cut N (2*m) (fun _ => a)) (Y : Cut M (2*n) (fun _ => b)) (S : Cut T (2*l) (fun _ => c))
  {d s : ℝ} (p : 0 < d) (q : 0 < s) (h : 36*(d*s) ≤ 1)

def copies (D : Set (Tile a b c)) : Events (ZMod (2*m)) (ZMod (2*n)) (ZMod (2*l)) a b c :=
  fun v => (turnX v.1 ∘ turnY v.2.1 ∘ turnT v.2.2) ⁻¹' D

omit [NeZero m] [NeZero n] [NeZero l] in
theorem copies_measurable {D : Set (Tile a b c)} (e : MeasurableSet D) (i : Board m n l) :
    MeasurableSet (copies D i) := by
  unfold copies
  apply e.preimage
  have f : Measurable (turnX (a := a) (b := b) (c := c) i.1) := by
    unfold turnX
    split
    · exact measurable_id
    exact flipX_measurable
  have g : Measurable (turnY (a := a) (b := b) (c := c) i.2.1) := by
    unfold turnY
    split
    · exact measurable_id
    exact flipY_measurable
  refine f.comp (g.comp ?_)
  unfold turnT
  split
  · exact measurable_id
  exact flipT_measurable

omit [NeZero m] [NeZero n] [NeZero l] in
theorem indicators_copies (D : Set (Tile a b c)) :
    indicators (copies (m := m) (n := n) (l := l) D) =
      replica (D.indicator fun _ => 1) := by
  funext i j k U
  by_cases e : turnX i (turnY j (turnT k U)) ∈ D <;>
    simp [indicators,replica,copies,e]

def repeatedEvent (D : Set (Tile a b c)) := occurs X.point Y.point S.point (copies D)

variable {E : Events (ZMod (2*m)) (ZMod (2*n)) (ZMod (2*l)) a b c}
include p q h

theorem physical (e : ∀ v, MeasurableSet (E v)) :
    (sampleLaw N M T d s).real (occurs X.point Y.point S.point E) ≤
      Chess.mean (fun i : Board m n l =>
        (sampleLaw N M T d s).real (repeatedEvent X Y S (E i))) := by
  have w (i : Board m n l) :
      (sampleLaw N M T d s).real (repeatedEvent X Y S (E i)) =
        mass X.point Y.point S.point (kernelLimit d s spatialPotential)
          (replica ((E i).indicator fun _ => 1)) / Z N M T d s := by
    rw [repeatedEvent,occurs_probability _ _ _ p q h (copies_measurable (e i)),
      indicators_copies]
  simp_rw [w,occurs_probability X.point Y.point S.point p q h e]
  exact chessboard X Y S p q h (indicators_good e)

theorem selected (e : ∀ v, MeasurableSet (E v))
    (D : Finset (Board m n l)) {P : ℝ} (a₀ : 0 ≤ P)
    (u : ∀ i ∈ D, (sampleLaw N M T d s).real (repeatedEvent X Y S (E i)) ≤
      P ^ Fintype.card (Board m n l)) :
    (sampleLaw N M T d s).real (occurs X.point Y.point S.point E) ≤ P ^ D.card := by
  have : IsProbabilityMeasure (sampleLaw N M T d s) := sample_probability p q h
  exact (physical X Y S p q h e).trans
    (Chess.selected D (fun _ => measureReal_nonneg) a₀ u (fun _ _ => measureReal_le_one))

theorem exceptional (e : ∀ v, MeasurableSet (E v))
    (v : Board m n l) {A : ℝ} (a₀ : 0 ≤ A)
    (u : ∀ i, i ≠ v → (sampleLaw N M T d s).real (repeatedEvent X Y S (E i)) ≤ A) :
    (sampleLaw N M T d s).real (occurs X.point Y.point S.point E) ≤
      A ^ (1 - 1/(Fintype.card (Board m n l):ℝ)) *
        (sampleLaw N M T d s).real (repeatedEvent X Y S (E v)) ^
          (1/(Fintype.card (Board m n l):ℝ)) :=
  (physical X Y S p q h e).trans
    (Chess.exceptional v (fun _ => measureReal_nonneg) a₀ u)

end MicroSlice.Tile

end KSVacuum.Haar.Forest.Rect.Mesh
