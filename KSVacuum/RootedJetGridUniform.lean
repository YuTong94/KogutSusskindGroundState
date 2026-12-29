import KSVacuum.RootedJetGridThreshold

/-!
# Common exponent, budget and spacing threshold for regular rectangular histories
-/

noncomputable section
open Filter Topology MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace ENNReal
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas Linearized TreeChart TreeChart.Series
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms
variable {X Y : ℕ} [NeZero X] [NeZero Y] {c B β α A C μ : ℝ}
variable {n i j l : ℕ} (t : GridRun X Y c B β n)
open Finset
open Linearized
variable {W : Finset (Σ k : ℕ, Window k)} {ρ τ H : ℝ}
  {U V : GridLevel X Y c B β} (h : GridMove U V)
variable {D b : ℝ} {z : ℕ → ℝ} {G : Entries}
  (u : t.Uses W) (s : t.Spacings z) (p : 0 < z 0) (e : z n ≤ b)
attribute [local irreducible] physicalRate physicalCharge depthAt flatExponent uniformCap

/-- The initial exponent and list budget determine a smaller positive
exponent and a finite cap. Only the final spacing range depends on the
regularity multiplier. The same constants apply to every length and count. -/
theorem uniform_iteration (q : WindowRatios W B β) (v : 0 < B) (m : 0 < β)
    (a : 0 < τ) (D : ℝ) :
    ∃ α A, 0 < α ∧ α ≤ τ ∧ 0 ≤ A ∧
      ∀ ρ, 0 < ρ → Weak.small fun b =>
        ∀ {X Y n : ℕ} [NeZero X] [NeZero Y] {c : ℝ} (t : GridRun X Y c B β n),
        t.Uses W → ∀ z, t.Spacings z → 0 < z 0 → z n ≤ b →
        t.Periods z (periodFactor W α A B β) →
        ∀ G, (t.level 0).Invariant G → Series.Admissible G τ D → t.Iterates G α A ρ z := by
  obtain ⟨α,p,d,l,h⟩ := common_exponent W B a m
  let A := uniformCap W α B β D
  refine ⟨α,A,p,d,uniformCap_nonneg,?_⟩
  intro ρ hρ
  apply (spacing_bound q p v hρ A).mono
  intro b _ _ r X Y n _ _ c t u z s f g e G inv t₀
  exact t.iterate p u (fun i d => h _ (u i d)) (admissible_rate t₀ d) l inv s
    (t.room_at u s f g r e) (t.ready_at u s f g r) le_rfl

end KSVacuum.Haar.Forest.Rect.Mesh
