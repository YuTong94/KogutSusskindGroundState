import KSVacuum.EllipticCoverEnergyFlowSeriesTile

/-!
# Cell powers on the cover and on the rectangular path agree exactly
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
variable [NeZero L] (d₁ : N ∣ L) (d₂ : M ∣ L) (v : Energy.Lattice) (i : Fin 3) (t : ℝ)

include d₁ d₂ h q hc

theorem mass_view :
    let S := track d₁ d₂ k c X
    let d := -(v.1:Fin T)
    cellMass g f X v c t i = ‖cut (tile g f N M L (lowerCorner m l v)) (onArc k c (S d) (S (d-1)) t i)‖^2 := by
  dsimp only
  rw [← arc_eq d₁ d₂ v.1 k X hc t,cut_norm,window,sq_sqrt (by positivity)]
  let A := inside (rectFrame T N M) k c t X
  let H := fun u : PeriodicGrid.Plane N M => ‖A i (v.1,u)‖^2
  have r := offsets_sum h q v H
  refine r.trans ?_
  rw [tile,sum_image (near_inj d₁ d₂ _ _ _).injOn]
  refine sum_congr rfl (fun z _ => ?_)
  change H z = H (projection d₁ d₂ (Forms.near g f L (lowerCorner m l v) z))
  rw [project_near]

theorem power_view :
    let S := track d₁ d₂ k c X
    let d := -(v.1:Fin T)
    quotientPower g f X v c t = cellPower k c t (tile g f N M L (lowerCorner m l v)) (S d) (S (d-1)) := by
  simp only [quotientPower,mass_view (X := X) h q hc d₁ d₂]
  rfl

end Flow

end Energy

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
