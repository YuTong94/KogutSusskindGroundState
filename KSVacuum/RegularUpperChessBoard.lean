import KSVacuum.RegularUpperChessAxes
import KSVacuum.RegularUpperChessLaw

/-!
# Three-dimensional chessboard inequality for the sampled physical law
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Physical.PW.Micro
namespace MicroSlice.Tile

variable {a b c N M T : ℕ}

variable {m n l : ℕ} [NeZero N] [NeZero M] [NeZero T] [NeZero m] [NeZero n] [NeZero l]
  (X : Cut N (2*m) (fun _ => a)) (Y : Cut M (2*n) (fun _ => b)) (S : Cut T (2*l) (fun _ => c))
  {d s : ℝ} (p : 0 < d) (q : 0 < s) (h : 36*(d*s) ≤ 1)

abbrev Board (m n l : ℕ) := ZMod (2*m) × ZMod (2*n) × ZMod (2*l)

omit [NeZero m] [NeZero n] [NeZero l] in
theorem replica_good {f : Tile a b c → ℝ} (u : BoundedMark f) :
    Good (replica (m := m) (n := n) (l := l) f) := by
  have g : Good (fun _ _ _ : Unit => f) := fun _ _ _ => u
  exact ((g.repeatX (m := m) ()).repeatY (m := n) ()).repeatT (m := l) ()

variable {F : Marks (ZMod (2*m)) (ZMod (2*n)) (ZMod (2*l)) a b c}
include p q h

theorem board_mass (u : Good F) :
    mass X.point Y.point S.point (kernelLimit d s spatialPotential) F ≤
      Chess.mean (fun v : Board m n l =>
        mass X.point Y.point S.point (kernelLimit d s spatialPotential)
          (replica (F v.1 v.2.1 v.2.2))) := by
  have k := (sampled_plane (N := N) (M := M) p q h).kernel.nonneg
  let R := mass X.point Y.point S.point (kernelLimit d s spatialPotential)
    (a := a) (b := b) (c := c)
  let A (i : ZMod (2*m)) := repeatX (m := m) (F i)
  let B (i : ZMod (2*m)) (j : ZMod (2*n)) := repeatY (m := n) (fun r => A i r j)
  have f (i) : Good (A i) := u.repeatX i
  have g (i j) : Good (B i j) := (f i).repeatY j
  exact Chess.three_axes (u := fun i => R (A i)) (v := fun i j => R (B i j))
    (w := fun i j k => R (replica (F i j k)))
    (equalX Y.point S.point p q h X u)
    (fun i => equalY X.point S.point p q h Y (f i))
    (fun i j => equalT X.point Y.point p q h S (g i j))
    (fun i => (f i).mass_nonneg _ _ _ k)
    (fun i j => (g i j).mass_nonneg _ _ _ k)
    (fun i j t => (replica_good (u i j t)).mass_nonneg _ _ _ k)

theorem chessboard (u : Good F) :
    mass X.point Y.point S.point (kernelLimit d s spatialPotential) F / Z N M T d s ≤
      Chess.mean (fun v : Board m n l =>
        mass X.point Y.point S.point (kernelLimit d s spatialPotential)
          (replica (F v.1 v.2.1 v.2.2)) / Z N M T d s) := by
  have k := (sampled_plane (N := N) (M := M) p q h).kernel.nonneg
  have z := (Z_positive N M T p q h).le
  rw [Chess.mean_scale ?_ z]
  · exact div_le_div_of_nonneg_right (board_mass X Y S p q h u) z
  intro v
  exact (replica_good (u v.1 v.2.1 v.2.2)).mass_nonneg _ _ _ k

end MicroSlice.Tile

end KSVacuum.Haar.Forest.Rect.Mesh
