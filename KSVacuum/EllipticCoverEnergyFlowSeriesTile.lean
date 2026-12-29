import KSVacuum.EllipticCoverEnergyFlowSeriesAxis
import KSVacuum.EllipticPeriodicFormCells

/-!
# A bijection from the local fine offsets to the actual rectangular cell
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
variable (v : Energy.Lattice)

def lowerCorner (m l : ℕ) (v : Energy.Lattice) : PeriodicGrid.Plane m l :=
  (v.2.1,v.2.2)

def finePosition (g f : AxisMap k) (N M : ℕ) (v : Energy.Lattice) (b : Point) : PeriodicGrid.Plane N M :=
  ((↑(b.1+g.t v.2.1):ZMod N),(↑(b.2+f.t v.2.2):ZMod M))

include h q

theorem offsets_bijective :
    Set.BijOn (finePosition g f N M v) (offsets g f v)
      ↑(region g f N M (lowerCorner m l v)) := by
  refine ⟨?_,?_,?_⟩
  · intro b hb
    obtain ⟨h₁,h₂⟩ := mem_product.mp hb
    exact mem_filter.mpr ⟨mem_univ _,Prod.ext (offset_member h h₁) (offset_member q h₂)⟩
  · intro b₁ hb₁ b₂ hb₂ eq
    obtain ⟨h₁,h₂⟩ := mem_product.mp hb₁
    obtain ⟨u₁,u₂⟩ := mem_product.mp hb₂
    exact Prod.ext (offset_inj h h₁ u₁ (congrArg Prod.fst eq))
      (offset_inj q h₂ u₂ (congrArg Prod.snd eq))
  intro y hy
  have a := (mem_filter.mp hy).2
  obtain ⟨i,hi,ei⟩ := offset_exists h (x := v.2.1) (u := y.1) (congrArg Prod.fst a)
  obtain ⟨j,hj,ej⟩ := offset_exists q (x := v.2.2) (u := y.2) (congrArg Prod.snd a)
  exact ⟨(i,j),mem_product.mpr ⟨hi,hj⟩,Prod.ext ei ej⟩

theorem offsets_sum {G : Type} [AddCommMonoid G] (H : PeriodicGrid.Plane N M → G) :
    ∑ b ∈ offsets g f v, H (finePosition g f N M v b) =
      ∑ y ∈ region g f N M (lowerCorner m l v), H y := by
  have r := offsets_bijective h q v
  exact sum_bij (fun b _ => finePosition g f N M v b)
    (fun _ a => r.mapsTo a) (fun _ a _ d e => r.injOn a d e)
    (fun _ p => by obtain ⟨u,a,d⟩ := r.surjOn p; exact ⟨u,a,d⟩) (fun _ _ => rfl)

end Flow

end Energy

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
