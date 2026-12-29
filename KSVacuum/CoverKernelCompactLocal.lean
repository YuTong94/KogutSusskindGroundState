import KSVacuum.CoarseFrameBandPins
import KSVacuum.CoverKernelCompactStage
import KSVacuum.RootedJetGridSpacing

/-!
# A single-window band estimate before choosing the maximum pitch
-/

noncomputable section
open Finset Real MeasureTheory
open scoped Classical ENNReal
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas Linearized TreeChart TreeChart.Series
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms

open ProbabilityTheory
variable {X Y k : ℕ} [NeZero X] [NeZero Y] {c B β α A ρ z : ℝ}
  {U V : GridLevel X Y c B β} {G F : Entries} {S W W' : ℝ}
  {h : GridMove U V}

def GridMove.AtCost (target : h.HistoryStep α A 1 z G F S W)
    (source : h.HistoryStep α A ρ z G F S W') (r : ℕ) (x y u : V.Links) (cost : ℝ) : Prop :=
  Bands.discount cost • ((((source.reference x).restrict (U.good ρ z)).prod
    ((source.reference y).restrict (U.good ρ z))).map fun j =>
      (j.1 ∘ Band.read U.N U.M U.T r false,j.2 ∘ Band.read U.N U.M U.T r true)) ≤
    ((target.reference u).restrict (U.good 1 z)).map fun j =>
      (j ∘ Band.read U.N U.M U.T r false,j ∘ Band.read U.N U.M U.T r true)

def LocalBand (w : Window k) (α A B β ρ a C d z : ℝ) : Prop :=
  ∀ {X Y : ℕ} [NeZero X] [NeZero Y] {c : ℝ} {U V : GridLevel X Y c B β}
    (P : Mesh k U.N U.M U.T V.N V.M V.T)
    (q : P.GridStep U.g U.f V.g V.f X Y c B β) (o : Ordinary P.time),
    let h : GridMove U V := ⟨k,w,P,q,o⟩
    (∀ t, P.time.axis.t t = t*k) →
    h.Room α A z → ∀ {G F : Entries} {S W W' : ℝ}, Series.Admissible G α A →
    ClassicalSymmetry G →
    ∀ (target : h.HistoryStep α A 1 z G F S W) (source : h.HistoryStep α A ρ z G F S W')
      {r R pad : ℕ}, Band.Room k U.T V.T r R pad → a * log (1/z) ≤ pad →
    ∀ x ∈ V.good ρ (k*z), ∀ y ∈ V.good ρ (k*z), ∀ u ∈ V.good 1 (k*z),
    u ∘ Band.read V.N V.M V.T R false = x ∘ Band.read V.N V.M V.T R false →
    u ∘ Band.read V.N V.M V.T R true = y ∘ Band.read V.N V.M V.T R true →
    GridMove.AtCost target source r x y u (C * V.sites * (z^4 + Scales.tail d z))

/-- The analytic task concerns one fixed window and does not mention a finite run. -/
def WindowBands (w : Window k) (α A B β : ℝ) : Prop :=
  Weak.small fun ρ => ρ ≤ 1 → ∃ a C d : ℝ, 0 ≤ a ∧ 0 ≤ C ∧ 0 < d ∧
    Weak.small (LocalBand w α A B β ρ a C d)

end KSVacuum.Haar.Forest.Rect.Mesh
