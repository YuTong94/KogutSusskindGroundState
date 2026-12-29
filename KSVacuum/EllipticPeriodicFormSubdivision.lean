import KSVacuum.EllipticPeriodicFormRecovery

/-!
# Subdivision attains the rescaled action on the original rectangle
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open MeasureTheory Filter LinearMap
open scoped InnerProductSpace ComplexConjugate Topology
variable {n b d k N m L : ℕ} {i j : ℤ}
namespace PeriodicGrid

open Exhaustion
open Fin.CommRing
variable {T M l : ℕ} [NeZero N] [NeZero T]
  {B c α R t H : ℝ} {a : Fin 3} {S : Fin T → Slice N} {P Q U V : Slice N}
open Exhaustion.Energy
variable [NeZero M] [NeZero L] (h : N ∣ L) (q : M ∣ L)
variable {X Y : VectorField (Rect T N M) 2} {g f : AxisMap k}
variable {h : N ∣ L} {q : M ∣ L} {A : RectPath h q k c Y}
  [NeZero m] [NeZero l] {W : VectorField (Rect T m l) 2}
namespace Forms

variable {p r : ℕ} {u v : AxisMap r} {e w : AxisMap p}
  (hx : Cascade g u e) (hy : Cascade f v w)
  (i : Fin 3) (x y τ : ℤ)
open Blocking
variable [NeZero p] (h : N ∣ L) (q : M ∣ L)
  (J : VectorField (Rect (T*p) N M) 2) (t : Fin T)
  (F : Data (T*p) m l) (z : Site L)
  (lev : Level k r (p:ℝ)⁻¹) (hc : 0 < c)

include lev

omit [NeZero N] [NeZero M] [NeZero p] in
theorem expansion_invariant (X : VectorField (Rect T N M) 2) (d : Fin (T*p)) (i : Fin 3) :
    Invariant h q (component i L (Blocking.expand lev c (track h q k c X) d).field) := by
  rw [Blocking.expand]
  by_cases b : i = 2
  · subst i
    rw [chain_time]
    exact boundary_invariant h q X k c _ 2
  simp only [chain,SplitTime.recover,SplitTime.sample,SplitTime.fill_space _ _ b,
    SplitTime.offset,sub_self,sum_const_zero,map_zero,sub_zero,Segment.X,Segment.time_zero]
  exact path_invariant h q X k c _ _ b

theorem expansion_exact (X : VectorField (Rect T N M) 2)
    (e : ∀ t, (track h q r c J t).field =
      (Blocking.expand lev c (track h q k c X) t).field) : shrink p J = X := by
  have a : forward (track h q r c J) = forward (Blocking.expand lev c (track h q k c X)) :=
    funext fun t => e (-t)
  apply track_unique h q k c
  intro d
  have b := shrink_field h q J (-d) k r c
  rw [compress,a] at b
  simpa only [forward,neg_neg] using b.trans (show
    forward (pack p (forward (Blocking.expand lev c (track h q k c X)))) (-d) =
    forward (track h q k c X) (-d) from compress_expand lev c _ _)

include hc in
theorem expansion_exists (X : VectorField (Rect T N M) 2) :
    ∃ J : VectorField (Rect (T*p) N M) 2, shrink p J = X ∧
      rectAction r c J = (p:ℝ)⁻¹ * rectAction k c X := by
  let L := N*M
  let : NeZero L := inferInstanceAs (NeZero (N*M))
  have h : N ∣ L := dvd_mul_right _ _
  have q : M ∣ L := dvd_mul_left _ _
  obtain ⟨J,b⟩ := track_exists h q r c _ (expansion_invariant h q lev X)
  exact ⟨J,expansion_exact h q J lev X b,expand_amount h q J hc lev X b⟩

end Forms

end PeriodicGrid

end KSVacuum.Uneven.Slab.Elliptic
