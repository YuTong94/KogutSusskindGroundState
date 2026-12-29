import KSVacuum.EllipticCoverEnergyFlowEntries

/-!
# The two weighted absolute row sums of draft (29) on the full cover
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open MeasureTheory Filter LinearMap
open scoped InnerProductSpace ComplexConjugate Topology
variable {n b d k N m L : ℕ} {i j : ℤ}
namespace Exhaustion

open scoped ENNReal
namespace Energy

namespace Flow

open PeriodicGrid Fin.CommRing
variable {r : ℕ} {g f g' f' : AxisMap k} {j : Index}
  {B c α R t : ℝ} {a : Fin 3} {x y τ u v : ℤ}
  {X Y : VectorField Energy.Lattice 2}
variable {G H : AxisMap r} (z : CompleteGrid g f c B α)
    (hc : 0 < c) (e : scale c ≤ B) (w : Rate B α) (s : Level k r R)
    (p : Testable G H) (i l d : ℤ)

def cost (B α : ℝ) := (spacePrice B α + timePrice B α) * exp 1 * shell (α/2/2/2)

theorem cost_nonneg (w : Rate B α) : 0 ≤ cost B α :=
  mul_nonneg (mul_nonneg (add_nonneg (spacePrice_nonneg w.positive _)
    (timePrice_nonneg w.positive _)) (exp_pos _).le) (shell_nonneg _)

def CoverRows (g f : AxisMap k) (c γ C : ℝ) :=
  (∀ j, ∃ X, Pulse g f c j X) ∧
  ∀ {r : ℕ} {R : ℝ}, Level k r R → ∀ {G H : AxisMap r}, Testable G H →
    ∀ (i l d : ℤ) (X : Index → VectorField Energy.Lattice 2), (∀ j, Pulse g f c j (X j)) →
    let v := cellAt g f (d,G.t i,H.t l)
    (∀ t ∈ Set.Icc (0:ℝ) 1, Row v γ (C*R^2*loss R)
      (fun j => spatialRead G H k c R t (X j) i l 0 0 d)) ∧
    (∀ a, a ≠ 2 → ∀ t : ℝ, 0 ≤ t → t+R ≤ 1 → Row v γ (C*R^2)
      (fun j => temporalRead G H k c R t (X j) a i l 0 0 d))

include z hc e w in
theorem CompleteGrid.rows : CoverRows g f c (α/2/2/2) (cost B α) := by
  refine ⟨z.attained hc,?_⟩
  intro r R s G H p i l d X q
  have h := spacePrice_nonneg w.positive α
  have a := timePrice_nonneg w.positive α
  have b := loss_pos s.base s.le
  have u := shell_nonneg (α/2/2/2)
  constructor
  · intro t ht
    refine Row.mono (decay_row w g f (d,G.t i,H.t l)
      (C := spacePrice B α * R^2 * loss R) (by positivity)
      (fun j => (q j).space z hc e w s p i l d ht)) ?_
    unfold cost
    exact (le_add_of_nonneg_right
      (show 0 ≤ timePrice B α * exp 1 * shell (α/2/2/2) * R^2 * loss R by positivity)).trans_eq
        (by ring)
  intro a₀ ha t ht hr
  refine Row.mono (decay_row w g f (d,G.t i,H.t l)
    (C := timePrice B α * R^2) (by positivity)
    (fun j => (q j).time z hc e w s p i l d ha ht hr)) ?_
  unfold cost
  exact (le_add_of_nonneg_left
    (show 0 ≤ spacePrice B α * exp 1 * shell (α/2/2/2) * R^2 by positivity)).trans_eq (by ring)

theorem infinite_rows {c₀ c₁ : ℝ} (h₀ : 0 < c₀) (h₁ : c₀ ≤ c₁) :
    ∃ γ C : ℝ, 0 < γ ∧ 0 ≤ C ∧
    ∀ {c : ℝ}, c ∈ Set.Icc c₀ c₁ →
      CoverRows identityAxis identityAxis c γ C ∧
      ∀ {n b : ℕ} (s p : Pattern n) (hb : 0 < b),
        CoverRows (s.axis hb) (p.axis hb) c γ C := by
  have u := h₀.trans_le h₁
  obtain ⟨α,w,r⟩ := common_rate (show 0 < 3/c₀+c₁ by positivity)
  refine ⟨_,_,half_pos (quarter_rate w).pos,cost_nonneg w,?_⟩
  intro c q
  have p := h₀.trans_le q.1
  have e := (compact_parameters h₀ q 0).aspect
  exact ⟨(complete_unit p e w r).rows p e w,fun s u hb =>
    (complete_word s u hb p e w r).rows p e w⟩

end Flow

end Energy

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
