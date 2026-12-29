import KSVacuum.EllipticPeriodicPaths
import KSVacuum.EllipticPeriodicInterior

/-!
# Attainment and equality for all continuous-time rectangular minimizers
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

theorem RectPath.lower (A : RectPath h q k c Y) (hc : 0 < c) : rectAction k c Y ≤ A.value := by
  have p : (0:ℝ) < (copies h q).card := by exact_mod_cast count_pos h q
  rw [value,le_div_iff₀ p,mul_comm,← track_energy h q k hc,← reduceAction]
  exact action_lower hc _

def Solves (g f : AxisMap k) (F : Coeff) (A : RectPath h q k c Y) :=
  rectRead g f Y = F ∧
  ∀ (Z : VectorField (Rect T N M) 2) (D : RectPath h q k c Z),
    rectRead g f Z = F → A.value ≤ D.value

abbrev Least (g f : AxisMap k) (m l : ℕ) (a : Fin 3) (A : RectPath h q k c Y) :=
  Solves g f (pointPulse T m l a) A

def canonical (h : N ∣ L) (q : M ∣ L) (k : ℕ) (c : ℝ) (Y : VectorField (Rect T N M) 2) :=
  rectangularArc h q (flat_periodic h q k c Y)

theorem Solves.lower {F : Coeff} (v : Solves g f F A) (hc : 0 < c)
    (Z : VectorField (Rect T N M) 2) (b : rectRead g f Z = F) :
    rectAction k c Y ≤ rectAction k c Z := by
  have e := v.2 Z (canonical h q k c Z) b
  rw [canonical,arc_value h q hc] at e
  exact (A.lower hc).trans e

theorem attain (hc : 0 < c) (w : Energy.Minimizes g f m l c a X)
    {u : Profiles (track h q k c X)} (p : PeriodicProfiles h q u) :
    Least g f m l a (rectangularArc h q p) := by
  refine ⟨w.1,fun Z D z => ?_⟩
  rw [arc_value h q hc]
  exact (w.2 Z z).1.trans (D.lower hc)

theorem Least.compare (v : Least g f m l a A) (hc : 0 < c) (w : Energy.Minimizes g f m l c a X) :
    A.value = rectAction k c X ∧ SameCurvature k c (track h q k c Y) (track h q k c X) := by
  have b := v.2 X (rectangularArc h q (flat_periodic h q k c X)) w.1
  rw [arc_value h q hc] at b
  have z := w.2 Y v.1
  exact ⟨le_antisymm b (z.1.trans (A.lower hc)),same_track h q hc (z.2 ((A.lower hc).trans b))⟩

theorem Solves.equality {F : Coeff} (v : Solves g f F A) (hc : 0 < c) :
    totalAction (reducePaths A.path) = Elliptic.energy k c (track h q k c Y) := by
  have b := v.2 Y (rectangularArc h q (flat_periodic h q k c Y)) v.1
  rw [arc_value h q hc] at b
  have p : (0:ℝ) < (copies h q).card := by exact_mod_cast count_pos h q
  have r := le_antisymm b (A.lower hc)
  rw [RectPath.value,div_eq_iff p.ne',mul_comm] at r
  rw [reduceAction,r,track_energy h q k hc]

theorem Least.interior (v : Least g f m l a A) (hc : 0 < c) (w : Energy.Minimizes g f m l c a X)
    (u : Interior h q k c α H X) : Interior h q k c α H Y := by
  intro d t ht z
  have b := (v.compare hc w).2 d t ht
  obtain ⟨s,r⟩ := u d t ht z
  change _ ∧ _
  constructor
  · intro i hi
    rcases show i = 0 ∨ i = 1 by omega with rfl|rfl
    · simp only [track] at b
      rw [b.1]
      exact s _ hi
    simp only [track] at b
    rw [b.2.1]
    exact s _ hi
  intro R hR e
  simp only [track] at b
  rw [b.2.2]
  exact r R hR e

end PeriodicGrid

end KSVacuum.Uneven.Slab.Elliptic
