import KSVacuum.EllipticCoverEnergyFlowSeriesOrbit

/-!
# The same centered pulse controls the cover and every rectangular periodization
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
variable (p : Based g g' x) (r : Based f f' y) (A : Response g' f' c B α a)
  (hg : g'.Repeats m N) (hf : f'.Repeats l M)

include p r z in
theorem centered_columns : Exhaustion.Columns g' f' := by
  obtain ⟨G,H,p',r',col,_⟩ := z x y 0
  have sam {u v : AxisMap k} (h : ∀ i b, u.pos i b = v.pos i b) : u.sample = v.sample := by
    funext a F j
    cases a <;> simp only [AxisMap.sample,↓reduceIte,Bool.false_eq_true,AxisMap.M,AxisMap.L,h]
  have eq : entry g' f' = entry G H := by
    funext i v w
    simp only [entry,Exhaustion.spatial,readC,readR,
      sam (u := g') (v := G) (fun i a => (p i a).trans (p' i a).symm),
      sam (u := f') (v := H) (fun i a => (r i a).trans (r' i a).symm)]
  unfold Exhaustion.Columns
  rw [eq]
  exact col

include p r hg hf hc in
theorem same_center {W : VectorField (Rect T m l) 2}
    (b : rectRead g f X = atLink T m l a τ x y) (u : Equilibrium g f c X W)
    (i : Fin 3) (v : Energy.Lattice) (t : ℝ) :
    inside (rectFrame T N M) k c t X i (Energy.quotient T N M v) =
      inside (rectFrame T N M) k c t (A.field T N M) i
        (Energy.quotient T N M (v-(τ,g.t x,f.t y))) := by
  have a₀ := (centered_iff p r).mpr b
  have s := A.minimum hg hf hc (T := T)
  have w := s.2 _ a₀
  have e : rectAction k c (reposition (base g f τ x y) X) ≤
      rectAction k c (A.field T N M) := by
    have q₀ := (u.minimum hc (reposition (-(base g f τ x y)) (A.field T N M))
      (((centered_iff p r).mp (by rw [undo]; exact s.1)).trans b.symm)).1
    rw [rectAction,rectAction,moved_action _ _ hc] at q₀ ⊢
    exact q₀
  have q₀ := same_inside c t (w.2 e)
  rw [← move_inside _ _ _ _ hc] at q₀
  rw [← q₀,map_sub,reposition,move_at,base,sub_add_cancel]

end Flow

end Energy

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
