import KSVacuum.CoverKernelCompactReading

/-!
# Reversing a finite physical run into a tower with matched bands
-/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal
namespace KSVacuum.Physical.Microscopic
open Haar Transfer Bands TimeRing Scales

variable {n : ℕ} {w : Costs} {T D : ℕ → Type}
  [∀ i, MeasurableSpace (T i)] [∀ i, MeasurableSpace (D i)]
  [∀ i, StandardBorelSpace (T i)] [∀ i, Nonempty (T i)]
  [∀ i, MeasurableEq (D i × D i)]
  {Ω L : Type} [MeasurableSpace Ω] [MeasurableSpace L]
  {μ : Measure Ω} {ν : Measure L} {e : Endpoints μ ν}

/-- Stages are indexed in the physical blocking order. At step i the parent has
index i+1, and the loss and volume are written in the parent units. -/
structure Template (w : Costs) (X : ∀ i, i ≤ n → Stage (T i) (D i)) where
  z : ℕ → ℝ
  v : ℕ → ℝ
  l : ℕ → ℝ
  spacing : ∀ i, i ≤ n → 0 < z i
  coarse : z n ≤ w.cutoff
  step : ∀ i < n, 2*z i ≤ z (i+1)
  volume : ∀ i < n, 0 ≤ v i ∧ v i*(z (i+1))^3 ≤ w.volume
  loss : ∀ i < n, l i ≤ w.C * v i * (z (i+1)^4 + tail w.c (z (i+1)))
  fill : (X n le_rfl).Dominates (discount w.D)
  matching : ∀ i, ∀ h : i < n, (X (i+1) h).Descent (X i h.le) (discount (l i))

namespace Template
variable {X : ∀ i, i ≤ n → Stage (T i) (D i)} (a : Template w X)

def tower (r : Reading e w (X (n-n) (Nat.sub_le ..))) : Tower w Ω where
  T i := T (n-i)
  B i := D (n-i)
  X i := X (n-i) (Nat.sub_le ..)
  n := n
  plane := r.plane
  meas := r.meas
  a i := a.z (n-i)
  v i := a.v (n-(i+1))
  l i := a.l (n-(i+1))
  spacing i := a.spacing _ (Nat.sub_le ..)
  coarse := by simpa only [Nat.sub_zero] using a.coarse
  step i h := by
    rw [show n-i = n-(i+1)+1 by omega]
    exact a.step _ (by omega)
  volume i h := by
    rw [show n-i = n-(i+1)+1 by omega]
    exact a.volume _ (by omega)
  loss i h := by
    rw [show n-i = n-(i+1)+1 by omega]
    exact a.loss _ (by omega)
  fill := a.fill
  matchBands i h := by
    have aux (j k : ℕ) (p : j ≤ n) (q : k ≤ n) (b : j = k+1) :
        (X j p).Descent (X k q) (discount (a.l k)) := by
      subst j
      exact a.matching k p
    exact aux (n-i) (n-(i+1)) (Nat.sub_le ..) (Nat.sub_le ..) (by omega)

def reference (r : Reading e w (X 0 (Nat.zero_le _))) : GeneralReference e w :=
  let u : Reading e w (X (n-n) (Nat.sub_le ..)) := by
    have aux (j : ℕ) (p : j ≤ n) (b : j = 0) : Reading e w (X j p) := by
      subst j
      exact r
    exact aux _ _ (Nat.sub_self n)
  Reading.reference (a.tower u) u rfl

end Template

end KSVacuum.Physical.Microscopic
