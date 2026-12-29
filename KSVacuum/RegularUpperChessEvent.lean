import KSVacuum.RegularUpperChessArray
import KSVacuum.RegularUpperChessLaw

/-!
# Indicator marks and simultaneous tile events
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Physical.PW.Micro
namespace MicroSlice.Tile

variable {a b c N M T : ℕ}

variable {I J H : Type} {m : ℕ}

variable [Fintype I] [Fintype J] [Fintype H]
  (x : I → ZMod N) (y : J → ZMod M) (t : H → ZMod T)

abbrev Events (I J H : Type) (a b c : ℕ) := I × J × H → Set (Tile a b c)

def indicators (E : Events I J H a b c) : Marks I J H a b c :=
  fun i j k => (E (i,j,k)).indicator fun _ => 1

def occurs (E : Events I J H a b c) : Set (Edge N M T → GroupQ) :=
  {U | ∀ v : I × J × H, read (x v.1) (y v.2.1) (t v.2.2) U ∈ E v}

variable {E : Events I J H a b c}

omit [Fintype I] [Fintype J] [Fintype H] in
theorem indicators_good (e : ∀ v, MeasurableSet (E v)) : Good (indicators E) :=
  fun i j k => BoundedMark.of_indicator (e (i,j,k))

theorem occurs_measurable (e : ∀ v, MeasurableSet (E v)) :
    MeasurableSet (occurs x y t E) := by
  rw [occurs,Set.ofPred_forall]
  exact MeasurableSet.iInter fun v => (e v).preimage (read_measurable _ _ _)

theorem occurs_indicator (E : Events I J H a b c) :
    (occurs x y t E).indicator (fun _ => (1:ℝ)) = array x y t (indicators E) := by
  funext U
  by_cases d : U ∈ occurs x y t E
  · rw [Set.indicator_of_mem d]
    symm
    exact prod_eq_one fun i _ => prod_eq_one fun j _ => prod_eq_one fun k _ =>
      Set.indicator_of_mem (d (i,j,k)) _
  rw [Set.indicator_of_notMem d]
  change ¬∀ v : I × J × H, read (x v.1) (y v.2.1) (t v.2.2) U ∈ E v at d
  obtain ⟨⟨i,j,k⟩,e⟩ := not_forall.mp d
  symm
  exact prod_eq_zero (mem_univ i) (prod_eq_zero (mem_univ j)
    (prod_eq_zero (mem_univ k) (Set.indicator_of_notMem e _)))

variable [NeZero N] [NeZero M] [NeZero T] {d s : ℝ}

theorem occurs_probability (p : 0 < d) (q : 0 < s) (h : 36*(d*s) ≤ 1)
    (e : ∀ v, MeasurableSet (E v)) :
    (sampleLaw N M T d s).real (occurs x y t E) =
      mass x y t (kernelLimit d s spatialPotential) (indicators E) / Z N M T d s := by
  rw [sample_indicator p q h (occurs_measurable x y t e),occurs_indicator]
  rfl

end MicroSlice.Tile

end KSVacuum.Haar.Forest.Rect.Mesh
