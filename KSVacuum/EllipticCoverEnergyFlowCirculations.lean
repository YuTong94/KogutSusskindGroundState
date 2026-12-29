import KSVacuum.EllipticCoverEnergyFlowHilbert

/-!
# Full cover (29) written as the signed sums of four lifted angles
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

def AngleRows (g f : AxisMap k) (c γ C : ℝ) :=
  (∀ j, ∃ X, Pulse g f c j X) ∧
  ∀ {r : ℕ} {R : ℝ}, Level k r R → ∀ {G H : AxisMap r}, Testable G H →
    ∀ (i l d : ℤ) (X : Index → Fields₂), (∀ j, Pulse g f c j (X j)) →
    let v := cellAt g f (d,G.t i,H.t l)
    (∀ t ∈ Set.Icc (0:ℝ) 1, Row v γ (C*R^2*loss R)
      (fun j => spatialAngle G H k c t (X j) i l d)) ∧
    (∀ a, a ≠ 2 → ∀ t : ℝ, 0 ≤ t → t+R ≤ 1 → Row v γ (C*R^2)
      (fun j => temporalAngle G H k c R t (X j) a i l d))

theorem CoverRows.angles {γ C : ℝ} (u : CoverRows g f c γ C) : AngleRows g f c γ C := by
  refine ⟨u.1,?_⟩
  intro r R s G H p i l d X j
  obtain ⟨a,b⟩ := u.2 s p i l d X j
  constructor
  · intro t ht
    simp_rw [space_angle _ _ _ _ _ s]
    exact a _ ht
  intro i hi t ht hr
  simp_rw [time_angle _ _ _ _ _ s _ _ _ hi]
  exact b i hi t ht hr

theorem infinite_angles {c₀ c₁ : ℝ} (h₀ : 0 < c₀) (h₁ : c₀ ≤ c₁) :
    ∃ γ C : ℝ, 0 < γ ∧ 0 ≤ C ∧
    ∀ {c : ℝ}, c ∈ Set.Icc c₀ c₁ →
      AngleRows identityAxis identityAxis c γ C ∧
      ∀ {n b : ℕ} (s p : Pattern n) (hb : 0 < b),
        AngleRows (s.axis hb) (p.axis hb) c γ C := by
  obtain ⟨γ,C,a,b,v⟩ := infinite_rows h₀ h₁
  exact ⟨γ,C,a,b,fun h => ⟨(v h).1.angles,fun s p hb => ((v h).2 s p hb).angles⟩⟩

end Flow

end Energy

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
