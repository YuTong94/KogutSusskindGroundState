import KSVacuum.RectInfluenceComparison

/-!
# Exact signed additive words for tangents of the normalized blocking map
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace
namespace KSVacuum.Haar.Forest.Rect.Linearized

open Atlas TreeChart Multiplicative Mesh StarBlock Finset
variable {k n m l r N M T : ℕ}
  {U : ℝ → Edge N M T → GroupQ} {A : Edge N M T → ℍ}
  (h : Tangent U A) (P : Mesh k N M T n m l) (x : Vert N M T) (v : Vert n m l)
  (i : Fin 3) (a b d : ℤ) (p : Port)

def additiveWord (P : Mesh k N M T n m l) (A : Edge N M T → ℍ) (v : Vert n m l)
    (p : Port) (z : Sample k) :=
  (P.word (TreeChart.linear A) (shift z.1) (shift z.2) v p).toAdd

def read (P : Mesh k N M T n m l) (A : Edge N M T → ℍ) (e : Edge n m l) :=
  avg (additiveWord P A e.1 (e.2,false))

include h

theorem connector_tangent :
    Rate (fun t => connector (U t) x a b) (connector (TreeChart.linear A) x a b).toAdd := by
  rw [connector,toAdd_mul]
  exact (walk_rate _ _ h _).mul (walk_rate _ _ h _)

theorem detour_tangent : Rate (fun t => detour (U t) x i a b d)
    (detour (TreeChart.linear A) x i a b d).toAdd := by
  rw [detour,toAdd_mul,toAdd_mul,toAdd_inv]
  exact ((connector_tangent h x a b).mul (walk_rate _ _ h _)).mul (connector_tangent h _ a b).inv

theorem word_tangent (z : Sample k) :
    Rate (fun t => P.word (U t) (shift z.1) (shift z.2) v p) (additiveWord P A v p z) :=
  detour_tangent h _ _ _ _ _

end KSVacuum.Haar.Forest.Rect.Linearized
