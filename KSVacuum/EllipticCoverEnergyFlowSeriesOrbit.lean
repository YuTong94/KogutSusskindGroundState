import KSVacuum.EllipticCoverEnergyFlowCovariant
import KSVacuum.EllipticPeriodicFormColumns

/-!
# Unfolding a rectangular impulse on the covering lattice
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

open PeriodicGrid PeriodicGrid.Forms Fin.CommRing
variable {T M l : ℕ} {g f g' f' : AxisMap k} {j : Index} {v : Energy.Lattice}
  {B c α γ J K t : ℝ} {a : Fin 3} {x y τ : ℤ}
  {X Y : VectorField (Rect T N M) 2}
variable [NeZero T] [NeZero N] [NeZero M] [NeZero m] [NeZero l]
  (h : g.Repeats m N) (q : f.Repeats l M)
  (z : CompleteGrid g f c B α) (hc : 0 < c) (D : Responses g f c)
  (fam : Family g f m l N M c B α) (e : scale c ≤ B) (w : Rate B α)
  (U : Forms.Columns g f T m l N M c) (F : Data T m l)

def imageIndex (T m l : ℕ) (j : Index) (d : Energy.Lattice) :=
  Energy.offset (-(stride T m l d)) j

theorem orbit_inj (j : Index) : Function.Injective (imageIndex T m l j) := by
  intro b d h
  have w : (j.1,j.2.2) + -(stride T m l b) = (j.1,j.2.2) + -(stride T m l d) :=
    congrArg (fun i => (i.1,i.2.2)) h
  exact stride_inj (0 : Energy.Lattice) (congrArg (0 + ·) (neg_injective (add_left_cancel w)))

omit [NeZero T] [NeZero m] [NeZero l] in
theorem orbit_member (j i : Index) :
    i ∈ Set.range (imageIndex T m l j) ↔ i.2.1 = j.2.1 ∧
      Energy.quotient T m l (i.1,i.2.2) = Energy.quotient T m l (j.1,j.2.2) := by
  rw [translate_iff]
  constructor
  · rintro ⟨d,rfl⟩
    exact ⟨rfl,-d,by simp [stride,imageIndex,Energy.offset]⟩
  rintro ⟨h,d,r⟩
  refine ⟨-d,?_⟩
  have w : -(stride T m l (-d)) = stride T m l d := by simp [stride]
  rw [imageIndex,w]
  have r₁ := congrArg Prod.fst r
  have r₂ := congrArg Prod.snd r
  exact Prod.ext r₁ (Prod.ext h.symm r₂)

theorem unfold_pulse {u : Index → ℂ} {b : ℂ}
    (s : HasSum (fun d => u (imageIndex T m l (τ,a,x,y) d)) b) :
    HasSum (fun i => atLink T m l a τ x y i * u i) b := by
  have v (i) (hi : i ∉ Set.range (imageIndex T m l (τ,a,x,y))) : atLink T m l a τ x y i * u i = 0 := by
    simp only [atLink,pulseAt]
    rw [ite_eq_right (mt (orbit_member _ _).mpr hi),zero_mul]
  apply ((orbit_inj (T := T) (m := m) (l := l) (τ,a,x,y)).hasSum_iff v).mp
  apply s.congr_fun
  intro d
  have u₁ : atLink T m l a τ x y (imageIndex T m l (τ,a,x,y) d) = 1 :=
    ite_eq_left ((orbit_member _ _).mp ⟨d,rfl⟩)
  simp only [Function.comp_apply,u₁,one_mul]

end Flow

end Energy

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
