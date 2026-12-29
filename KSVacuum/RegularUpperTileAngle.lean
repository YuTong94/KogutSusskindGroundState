import KSVacuum.RegularUpperTileView
import KSVacuum.RegularUpperFaces

/-!
# The round angle depends only on the chordal error of the face
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

namespace MicroSlice.Tile.Local

variable {A B C a b c k N M T n m l : ℕ}

def compare (g h : GroupQ) := roundDistance (reprQ (g*h⁻¹))

theorem compare_range (g h : GroupQ) : 0 ≤ compare g h ∧ compare g h ≤ 2*π :=
  ⟨mul_nonneg zero_le_two (arccos_nonneg _),mul_le_mul_of_nonneg_left (arccos_le_pi _) zero_le_two⟩

theorem compare_le {g h u w : GroupQ} (e : dist g h ≤ dist u w) :
    compare g h ≤ compare u w := by
  obtain ⟨a,b⟩ := compare_range u w
  exact (round_chord g h a b).mpr (e.trans ((round_chord u w a b).mp le_rfl))

def angle (U : Edge N M T → GroupQ) (v : Vert N M T) (i j : Fin 3) :=
  compare (U (v,i) * U (v+step i,j)) (U (v,j) * U (v+step j,i))

theorem angle_congr {U : Edge N M T → GroupQ} {V : Edge n m l → GroupQ}
    {v : Vert N M T} {w : Vert n m l} {i j : Fin 3}
    (h : Folding.face U v i j = Folding.face V w i j) :
    angle U v i j = angle V w i j :=
  (compare_le h.le).antisymm (compare_le h.ge)

theorem angle_cont (v : Vert N M T) (i j : Fin 3) :
    Continuous (fun U => angle U v i j) := by
  have t : Continuous reprQ := continuous_subtypeVal
  have d : Continuous roundDistance :=
    continuous_const.mul (Real.continuous_arccos.comp Quaternion.continuous_re)
  have f (a : Edge N M T) : Continuous (fun U : Edge N M T → GroupQ => U a) := continuous_apply a
  exact d.comp (t.comp (((f (v,i)).mul (f (v+step i,j))).mul
    ((f (v,j)).mul (f (v+step j,i))).inv))

theorem angle_diag (U : Edge N M T → GroupQ) (v : Vert N M T) (i : Fin 3) :
    angle U v i i = 0 := by
  simp [angle,compare,roundDistance]

end MicroSlice.Tile.Local

end KSVacuum.Haar.Forest.Rect.Mesh
