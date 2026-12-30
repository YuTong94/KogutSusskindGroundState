import KSVacuum.WeakMicroMotion
import KSVacuum.WeakGaussianMatch

/-!
# The closing colour rotation and the transported upper boundary of each slab
-/

noncomputable section
open Filter Topology Finset Real MeasureTheory
open scoped Classical Quaternion unitInterval
namespace KSVacuum.Weak.Gaussian.Micro

open Hodge Oscillator Physical Physical.MicroEuler PW.Micro Haar.Forest.Rect.TreeChart

open Haar Coordinates
variable {N n M : ℕ} (hn : 0 < N) (r : Plan N M)
  (Ω : GroupQ) (z : Coordinates.Space hn (Fin n)) (y : Fin n → Mesh.Vector N)
  (u : Fin n → Gauge hn) {x c : ℝ}

theorem Y_turn (a : Mesh.Vector N) :
    Y hn r x (turn hn r Ω a) = Colour.act Ω (Y hn r x a) := by
  have e : Mesh.expand (basis hn r 0) (turn hn r Ω a) =
      Colour.rotation hn Ω (Mesh.expand (basis hn r 0) a) :=
    Mesh.expand_unique _ _ _ fun _ => rfl
  rw [Y,Y,e,← map_smul,Colour.rotated]

theorem Y_next (j : Fin n) (v : Site) (d : Axis) :
    Y hn r x (next (turn hn r Ω) y j) v d =
      Twisted.spin Ω j (Y hn r x (y (finRotate n j)) v d) := by
  rw [next,Twisted.spin,TerminalChart.seam]
  split
  · rw [Y_turn]
    rfl
  · rw [Twisted.turn_one]

theorem last
    (hs : ∀ i, spatial hn z i = Linear.treeMap hn (Y hn r x (y i)))
    (ht : ∀ i v, temporal hn z i v = based hn (u i) v + Linear.primitive hn (Y hn r x (y i)) v -
      Twisted.spin Ω i (Linear.primitive hn (Y hn r x (y (finRotate n i))) v))
    (j : Fin n) :
    motion hn r x c (y j) (next (turn hn r Ω) y j) (u j) 1 = back hn Ω z j := by
  rw [motion_one]
  funext v d
  simp only [Pi.sub_apply,Y_next hn r Ω y,back,hs,Linear.treeMap_apply,
    start,drift,Linear.gradient,ht,map_sub,map_add]
  abel

end KSVacuum.Weak.Gaussian.Micro
