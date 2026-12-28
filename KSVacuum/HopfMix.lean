import KSVacuum.HopfCoordinates

/-!
# Derivatives of the first radius along Haar-preserving rotations
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Quaternion unitInterval
namespace KSVacuum.Quadrature.Hopf
open Haar

set_option maxRecDepth 8000

def v (i : Bool) (q : GroupQ) := if i then -d q else -c q
def w (i : Bool) (q : GroupQ) := if i then -c q else d q

theorem cross_formula (i : Bool) (q : GroupQ) :
    cross i q = a q * v i q + b q * w i q := by
  cases i <;> simp [cross,v,w]
  ring

theorem other_sq (i : Bool) (q : GroupQ) : v i q^2 + w i q^2 = 1-t q := by
  rw [second]
  cases i <;> simp [v,w,add_comm]

theorem mix_formula (i : Bool) (x : ℝ) (q : GroupQ) :
    a (mix i x*q) = Real.cos x * a q + Real.sin x * v i q ∧
    b (mix i x*q) = Real.cos x * b q + Real.sin x * w i q ∧
    v i (mix i x*q) = Real.cos x * v i q - Real.sin x * a q ∧
    w i (mix i x*q) = Real.cos x * w i q - Real.sin x * b q := by
  have h : reprQ (mix i x * q) = mixQ i x * reprQ q := map_mul reprQ _ _
  cases i <;> simp [v,w,a,b,c,d,h,mixQ] <;> constructor <;>
    repeat' first | constructor | ring

theorem der_pair (i : Bool) (q : GroupQ) (x : ℝ) :
    HasDerivAt (fun y => a (mix i y*q)) (v i (mix i x*q)) x ∧
    HasDerivAt (fun y => b (mix i y*q)) (w i (mix i x*q)) x ∧
    HasDerivAt (fun y => v i (mix i y*q)) (-a (mix i x*q)) x ∧
    HasDerivAt (fun y => w i (mix i y*q)) (-b (mix i x*q)) x := by
  have h := fun y => mix_formula i y q
  simp only [(h _).1,(h _).2.1,(h _).2.2.1,(h _).2.2.2]
  have k := Real.hasDerivAt_cos x
  have l := Real.hasDerivAt_sin x
  refine ⟨?_,?_,?_,?_⟩
  · convert (k.mul_const (a q)).add (l.mul_const (v i q)) using 1
    ring
  · convert (k.mul_const (b q)).add (l.mul_const (w i q)) using 1
    ring
  · convert (k.mul_const (v i q)).sub (l.mul_const (a q)) using 1
    ring
  · convert (k.mul_const (w i q)).sub (l.mul_const (b q)) using 1
    ring

theorem der_mix (i : Bool) (q : GroupQ) (x : ℝ) :
    HasDerivAt (fun y => t (mix i y*q)) (2*cross i (mix i x*q)) x ∧
    HasDerivAt (fun y => cross i (mix i y*q)) (1-2*t (mix i x*q)) x := by
  obtain ⟨h,k,l,m⟩ := der_pair i q x
  constructor
  · convert (h.pow 2).add (k.pow 2) using 1
    · rfl
    rw [cross_formula]
    norm_num
    ring
  simp only [cross_formula]
  convert (h.mul l).add (k.mul m) using 1
  have e := other_sq i (mix i x*q)
  unfold t at e ⊢
  linarith only [e]

end KSVacuum.Quadrature.Hopf
