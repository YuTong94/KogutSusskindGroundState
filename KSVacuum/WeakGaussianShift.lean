import KSVacuum.WeakGaussianPrimitive
import KSVacuum.WeakGaussianHistory

/-!
# Translating the based time fields, including the seam
-/

noncomputable section
open Real Finset MeasureTheory
open scoped Classical ENNReal
namespace KSVacuum.Weak.Gaussian

open Oscillator Haar Coordinates
open scoped Quaternion
variable {N M n k K m : ℕ} (hn : 0 < N) (r : Plan N M)
  {σ δ α x : ℝ} (Ω : GroupQ)

open Haar.Forest.Rect.TreeChart
open Linear

def boundary (x : ℝ) (y : Fin n → Mesh.Vector N) (i : Fin n) (v : Site) :=
  primitive hn (Y hn r x (y i)) v -
    Twisted.spin Ω i (primitive hn (Y hn r x (y (finRotate n i))) v)

def shift (x : ℝ) (y : Fin n → Mesh.Vector N) (i : Fin n) : Gauge hn :=
  record hn (boundary hn r Ω x y i)

theorem shift_recover (x : ℝ) (y : Fin n → Mesh.Vector N) (i : Fin n) (v : Site) :
    based hn (shift hn r Ω x y i) v = boundary hn r Ω x y i v := by
  apply record_recover
  · intro w a
    unfold boundary
    rw [primitive_periodic hn _ w a,primitive_periodic hn _ w a]
  · rw [boundary,primitive_origin,primitive_origin,map_zero,sub_zero]
  · intro w
    rw [boundary,Quaternion.re_sub,Twisted.spin,Colour.turn_re,
      primitive_angular hn (Y_skew hn r x _),primitive_angular hn (Y_skew hn r x _),sub_zero]

theorem continuous_shift (n : ℕ) (x : ℝ) : Continuous (shift (n := n) hn r Ω x) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  rintro ⟨v,a⟩
  have c (j : Fin n) := (continuous_primitive hn r x (liftSite v.val)).comp
    (show Continuous (fun y : Fin n → Mesh.Vector N => y j) from continuous_apply j)
  have p : Continuous (fun y : Fin n → Mesh.Vector N =>
      boundary hn r Ω x y i (liftSite v.val)) :=
    (c i).sub ((Twisted.spin Ω i).continuous.comp (c (finRotate n i)))
  change Continuous ((fun q => Initialization.part q a) ∘
    (fun y : Fin n → Mesh.Vector N => boundary hn r Ω x y i (liftSite v.val)))
  refine Continuous.comp ?_ p
  fin_cases a
  · exact Quaternion.continuous_imI
  · exact Quaternion.continuous_imJ
  · exact Quaternion.continuous_imK

def shifted (hx : 0 < x) (z : Coordinates.Space hn (Fin n)) :=
  (history hn r n hx z).2 - shift hn r Ω x (history hn r n hx z).1

theorem shifted_time (hx : 0 < x) (z : Coordinates.Space hn (Fin n)) (i : Fin n) (v : Site) :
    temporal hn z i v =
      based hn (shifted hn r Ω hx z i) v +
        primitive hn (Y hn r x ((history hn r n hx z).1 i)) v -
        Twisted.spin Ω i
          (primitive hn (Y hn r x ((history hn r n hx z).1 (finRotate n i))) v) := by
  let w := history hn r n hx z
  have e := congrFun (map_sub (basedField hn) (w.2 i) (shift hn r Ω x w.1 i)) v
  change based hn (shifted hn r Ω hx z i) v = temporal hn z i v -
    based hn (shift hn r Ω x w.1 i) v at e
  rw [e,shift_recover,boundary]
  dsimp only [w]
  abel

end KSVacuum.Weak.Gaussian
