import KSVacuum.RegularUpperTileReflection

/-!
# Coarse rectangular plaquette failures in intrinsic torus coordinates
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

namespace MicroSlice.Tile.Local

variable {A B C a b c k N M T n m l : ℕ}

def pointAt (x : ZMod N) (y : ZMod M) (z : ZMod T) (v : Place) : Vert N M T :=
  (x + ↑(coord v 0), y + ↑(coord v 1), z + ↑(coord v 2))

def Hit (θ : ℝ) (U : Edge N M T → GroupQ) (x : ZMod N) (y : ZMod M) (z : ZMod T) :=
  ∃ v i j, Core v i j ∧ θ < angle U (pointAt x y z v) i j

variable {θ : ℝ} {U : Edge N M T → GroupQ}

theorem front_iff (x y z : ℤ) :
    ((Coordinates.front x y z).view N M T).lift U ∈ fails θ ↔ Hit θ U x y z := by
  simp only [fails,Set.mem_ofPred_eq,Hit,Coordinates.front_angle]
  rfl

theorem Core.bounds {v : Place} {i j : Fin 3} (p : Core v i j) (q : Fin 3) :
    2 ≤ coord v q ∧ coord v q ≤ 6 := by
  have h := p q
  have := rise_nonneg i j q
  omega

theorem Core.small {v : Place} {i j : Fin 3} (ne : i ≠ j)
    (p : ∀ q, 2 ≤ coord v q ∧ coord v q ≤ 5) : Core v i j := by
  intro q
  have h := p q
  unfold rise
  split_ifs <;> omega

theorem hit_of_face (h : 0 ≤ θ) {x : ZMod N} {y : ZMod M} {z : ZMod T}
    {a b c : ℕ} (p : 2 ≤ a) (p' : a ≤ 5) (q : 2 ≤ b) (q' : b ≤ 5) (t : 2 ≤ c) (t' : c ≤ 5)
    {i j : Fin 3} (g : θ < angle U (x+↑a,y+↑b,z+↑c) i j) : Hit θ U x y z := by
  have e : i ≠ j := by
    intro l
    subst j
    rw [angle_diag] at g
    exact h.not_gt g
  let v : Place := ((a:ℤ),(b:ℤ),(c:ℤ))
  refine ⟨v,i,j,Core.small e ?_,?_⟩
  · intro u
    fin_cases u
    · change 2 ≤ (a:ℤ) ∧ (a:ℤ) ≤ 5
      omega
    · change 2 ≤ (b:ℤ) ∧ (b:ℤ) ≤ 5
      omega
    change 2 ≤ (c:ℤ) ∧ (c:ℤ) ≤ 5
    omega
  change θ < angle U (x+↑(a:ℤ),y+↑(b:ℤ),z+↑(c:ℤ)) i j
  simpa only [Int.cast_natCast] using g

end MicroSlice.Tile.Local

end KSVacuum.Haar.Forest.Rect.Mesh
