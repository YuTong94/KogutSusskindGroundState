import KSVacuum.EllipticCoverEnergyFlowRestored

/-!
# Estimate (29) for all minimizing absolutely continuous paths on the full lattice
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
variable {G H : AxisMap r} (A : Path k c X)

def PathRows (g f : AxisMap k) (c γ C : ℝ) :=
  (∀ j, ∃ (X : Fields₂) (A : Path k c X), A.Minimal g f j) ∧
  ∀ {r : ℕ} {R : ℝ}, Level k r R → ∀ {G H : AxisMap r}, Testable G H →
    ∀ (i l d : ℤ) (X : Index → Fields₂) (A : ∀ j, Path k c (X j)), (∀ j, (A j).Minimal g f j) →
    let v := cellAt g f (d,G.t i,H.t l)
    (∀ t ∈ Set.Icc (0:ℝ) 1, Row v γ (C*R^2*loss R)
      (fun j => (A j).space G H t i l d)) ∧
    (∀ a, a ≠ 2 → ∀ t : ℝ, 0 ≤ t → t+R ≤ 1 → Row v γ (C*R^2)
      (fun j => (A j).time G H R t a i l d))

theorem AngleRows.paths {γ C : ℝ} (u : AngleRows g f c γ C) (hc : 0 < c) :
    PathRows g f c γ C := by
  constructor
  · intro j
    obtain ⟨X,h⟩ := u.1 j
    exact ⟨X,_,h.minimal hc⟩
  intro r R s G H p i l d X A a
  obtain ⟨e,b⟩ := u.2 s p i l d X (fun j => (((A j).minimal_iff hc).mp (a j)).1)
  constructor
  · intro t ht
    have q (j) := (A j).space_eq (G := G) (H := H) hc (a j) ht i l d
    simp_rw [q]
    exact e _ ht
  intro m hm t ht hr
  have q (j) := (A j).time_eq (G := G) (H := H) hc (a j) s hm ht hr i l d
  simp_rw [q]
  exact b m hm t ht hr

theorem infinite_paths {c₀ c₁ : ℝ} (h₀ : 0 < c₀) (h₁ : c₀ ≤ c₁) :
    ∃ γ C : ℝ, 0 < γ ∧ 0 ≤ C ∧
    ∀ {c : ℝ}, c ∈ Set.Icc c₀ c₁ →
      PathRows identityAxis identityAxis c γ C ∧
      ∀ {n b : ℕ} (s p : Pattern n) (hb : 0 < b),
        PathRows (s.axis hb) (p.axis hb) c γ C := by
  obtain ⟨γ,C,a,b,v⟩ := infinite_angles h₀ h₁
  refine ⟨γ,C,a,b,?_⟩
  intro c h
  have e := h₀.trans_le h.1
  exact ⟨(v h).1.paths e,fun s p hb => ((v h).2 s p hb).paths e⟩

end Flow

end Energy

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
