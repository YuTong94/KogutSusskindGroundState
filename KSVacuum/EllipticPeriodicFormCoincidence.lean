import KSVacuum.EllipticPeriodicFormTwoLevels
import KSVacuum.EllipticBlockIterated

/-!
# Equality of all readbacks on the two minimizers under arbitrary temporal refinement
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
variable {s b : ℕ} [NeZero s] [NeZero b]
  (D : Columns g f T s b N M c) (U : Columns u v (T*p) m l N M c)
  (G : Data T s b)
  (h₀ : g.Repeats s N) (h₁ : f.Repeats b M)
  (v₀ : u.Repeats m N) (v₁ : v.Repeats l M)
  (z₀ : ChannelLeast U (upper e w) G F)
variable {d o : ℕ} [NeZero o] (A : Readback d L o) (level : Level r d R)

omit [NeZero N] [NeZero M] in
theorem field_same {V W : Fin T → Slice L} (k : ℕ) (c : ℝ) (e : ∀ t, (V t).field = (W t).field) :
    SameCurvature k c V W := by
  intro d t _
  simp only [slabVelocity,velocity,Elliptic.magnetic,e,and_self]

include hx hy hc v₀ v₁ h₀ h₁ z₀

theorem ChannelLeast.compression :
    SameCurvature k c (compress p (track h q r c (U.lift F))) (track h q k c (D.lift G)) := by
  have a := (z₀.both hx hy F hc D U G h₀ h₁ v₀ v₁).2.2
  apply SameCurvature.trans _ (same_track h q hc a)
  exact field_same k c fun d => by
    simpa only [forward,neg_neg] using (shrink_field h q (U.lift F) (-d) k r c).symm

include level in
theorem ChannelLeast.readings :
    SameReadings r k c R A (track h q r c (U.lift F)) (track h q k c (D.lift G)) := by
  have w := Level.of_ratio g.large e.large hx.units
  have a := shrink_equality h q (U.lift F) hc (z₀.both hx hy F hc D U G h₀ h₁ v₀ v₁).2.1
  have c₀ := z₀.compression hx hy h q F hc D U G h₀ h₁ v₀ v₁
  intro t j hj
  exact ⟨fun _ => space_from_compression w hc A level t hj a c₀,
    fun _ hi _ => time_from_compression w hc A level t hj a c₀ hi⟩

end Forms

end PeriodicGrid

end KSVacuum.Uneven.Slab.Elliptic
