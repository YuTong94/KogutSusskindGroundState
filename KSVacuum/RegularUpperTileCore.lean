import KSVacuum.RegularUpperTileAngle

/-!
# The observable on all plaquettes of the closed inner box of margin two
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

namespace MicroSlice.Tile.Local

variable {A B C a b c k N M T n m l : ℕ}

def rise (i j q : Fin 3) : ℤ :=
  (if i = q then 1 else 0) + (if j = q then 1 else 0)

theorem rise_nonneg (i j q : Fin 3) : 0 ≤ rise i j q := by
  unfold rise
  split_ifs <;> omega

def Core (v : Place) (i j : Fin 3) :=
  ∀ q, 2 ≤ coord v q ∧ coord v q + rise i j q ≤ 6

theorem Core.inside {v : Place} {i j : Fin 3} (e : Core v i j) :
    Inside 7 7 7 v ∧ Inside 7 7 7 (v+step i) ∧ Inside 7 7 7 (v+step j) ∧
    Inside 7 7 7 (v+step i+step j) := by
  have a (q : Fin 3) : extent 7 7 7 q = 7 := by fin_cases q <;> rfl
  refine ⟨?_,?_,?_,?_⟩ <;> intro q <;> have h := e q <;>
    unfold rise at h <;> simp only [a,coord_step] <;> split_ifs at * <;> omega

theorem Core.eq {v : Place} {i j : Fin 3} (e : Core v i j) {U V : Field}
    (d : Same 7 7 7 U V) : angle U v i j = angle V v i j := by
  obtain ⟨p,q,r,w⟩ := e.inside
  have w' : Inside 7 7 7 (v+step j+step i) := by rw [add_right_comm]; exact w
  rw [angle,angle,d _ _ p q,d _ _ p r,d _ _ q w,d _ _ r w']

def fails (θ : ℝ) : Set Field :=
  {U | ∃ v i j, Core v i j ∧ θ < angle U v i j}

theorem fails_measurable (θ : ℝ) : MeasurableSet (fails θ) := by
  let : Countable (ZMod 0) := inferInstanceAs (Countable ℤ)
  simp only [fails,Set.ofPred_exists,Set.ofPred_and]
  refine MeasurableSet.iUnion fun v => MeasurableSet.iUnion fun i =>
    MeasurableSet.iUnion fun j => MeasurableSet.inter ?_ ?_
  · by_cases e : Core v i j <;> simp [e]
  exact (isOpen_lt continuous_const (angle_cont v i j)).measurableSet

theorem Same.fails {U V : Field} (d : Same 7 7 7 U V) (θ : ℝ) :
    U ∈ Local.fails θ ↔ V ∈ Local.fails θ := by
  constructor
  · rintro ⟨v,i,j,h,e⟩
    exact ⟨v,i,j,h,(e.trans_eq (h.eq d))⟩
  rintro ⟨v,i,j,h,e⟩
  exact ⟨v,i,j,h,e.trans_eq (h.eq d.symm)⟩

end MicroSlice.Tile.Local

end KSVacuum.Haar.Forest.Rect.Mesh
