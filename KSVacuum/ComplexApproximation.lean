import KSVacuum.PlaneApproximation

/-!
# The three-channel interpolation commuting with the complex gradient
-/

noncomputable section
open Finset
namespace KSVacuum.Uneven

variable {n k b m N : ℕ} {x y i j : ℤ}


variable [NeZero m] [NeZero N] {g f : AxisMap k}
    (h : g.Regular m N) (p : f.Regular m N)

def reconstruct (g f : AxisMap k) (m N : ℕ) : Channels m →ₗ[ℂ] Channels N :=
  diagonal fun i => complexify (rect g f (decide (i = 0)) (decide (i = 1)) m N)

def smooth (g f : AxisMap k) (m N : ℕ) : Channels N →ₗ[ℂ] Channels N :=
  (reconstruct g f m N).comp (readout g f N m)

theorem smooth_apply (g f : AxisMap k) (u : Channels N) (i : Fin 3) :
    smooth g f m N u i = complexify
      (filtered g f (decide (i = 0)) (decide (i = 1)) m N) (u i) := by
  let a := decide (i = 0)
  let b := decide (i = 1)
  change complexify (rect g f a b m N) (complexify (average g f a b N m) (u i)) = _
  apply parts <;> simp only [re_complexify,im_complexify,rect_comp] <;> rfl

omit [NeZero N] in
theorem re_sub (u v : CPlane N) : realPart (u-v) = realPart u - realPart v := rfl
omit [NeZero N] in
theorem im_sub (u v : CPlane N) : imaginary (u-v) = imaginary u - imaginary v := rfl

include h p

theorem rectangular_gradient (D : ℂ) (v : CPlane m) :
    reconstruct g f m N (gradient 1 D v) =
      gradient k D (complexify (rect g f false false m N) v) := by
  funext i
  change complexify (rect g f (decide (i = 0)) (decide (i = 1)) m N)
    (gradient 1 D v i) = _
  fin_cases i <;> simp only [gradient,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two, Fin.zero_eta, Fin.reduceFinMk, decide_true, decide_false,
    show (1 : Fin 3) ≠ 0 by decide, show (0 : Fin 3) ≠ 1 by decide,
    show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]
  · apply parts <;> simp [fun u => (rect_gradient h p u).1]
  · apply parts <;> simp [fun u => (rect_gradient h p u).2]
  exact map_smul (complexify (rect g f false false m N)) D v

theorem approximate (a b : Bool) (u : CPlane N) :
    weight (complexify (filtered g f a b m N) u - u) ≤
    7000 * (weight (cdx k u) + weight (cdy k u)) + weight u / 100 := by
  simp only [weight_split,re_sub,im_sub,re_complexify,im_complexify,
    re_cdx,re_cdy,im_cdx,im_cdy]
  linarith only [plane_approximation h p a b (realPart u),
    plane_approximation h p a b (imaginary u)]

theorem poincare (u : CPlane N) (a : complexify (average g f false false N m) u = 0) :
    weight u ≤ 7100 * (weight (cdx k u) + weight (cdy k u)) := by
  have q : average g f false false N m (realPart u) = 0 := congrArg realPart a
  have s : average g f false false N m (imaginary u) = 0 := congrArg imaginary a
  simp only [weight_split,re_cdx,im_cdx,re_cdy,im_cdy]
  linarith only [plane_poincare h p _ q,plane_poincare h p _ s]

end KSVacuum.Uneven
