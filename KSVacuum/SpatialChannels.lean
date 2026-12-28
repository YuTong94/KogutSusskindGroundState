import KSVacuum.ComplexLift

/-!
# The actual linear constraint on two spatial directions and a time component
-/

noncomputable section
open Finset
namespace KSVacuum.Uneven

variable {n k b m N : ℕ} {x y i j : ℤ}

variable [NeZero m] [NeZero N] {g f : AxisMap k}
    (h : g.Repeats m N) (p : f.Repeats m N)


abbrev Channels (N : ℕ) := Fin 3 → CPlane N

def diagonal (A : Fin 3 → CPlane N →ₗ[ℂ] CPlane m) : Channels N →ₗ[ℂ] Channels m where
  toFun u i := A i (u i)
  map_add' u v := by funext i; exact map_add _ _ _
  map_smul' c u := by funext i; exact map_smul (A i) c (u i)

def readout (g f : AxisMap k) (N m : ℕ) : Channels N →ₗ[ℂ] Channels m :=
  diagonal fun i => complexify (average g f (decide (i = 0)) (decide (i = 1)) N m)

def extension (g f : AxisMap k) (m N : ℕ) [NeZero m] : Channels m →ₗ[ℂ] Channels N :=
  diagonal fun i => complexify (extend g f (decide (i = 0)) (decide (i = 1)) m N)

def gradient (k : ℕ) (D : ℂ) (v : CPlane N) : Channels N :=
  ![cdx k v,cdy k v,D • v]

include h p

theorem recover (u : Channels m) :
    readout g f N m (extension g f m N u) = u :=
  funext fun i => complex_inverse h p (decide (i = 0)) (decide (i = 1)) (u i)

theorem scaled_bound (u : Channels m) :
    ∑ i, cost k (extension g f m N u i) ≤ 40000000^2 * ∑ i, weight (u i) := by
  rw [mul_sum]
  exact sum_le_sum fun i _ => complex_bound h p (decide (i = 0)) (decide (i = 1)) (u i)

omit [NeZero N] in
theorem read_gradient (D : ℂ) (v : CPlane N) :
    readout g f N m (gradient k D v) =
      gradient 1 D (complexify (average g f false false N m) v) := by
  funext i
  change complexify (average g f (decide (i = 0)) (decide (i = 1)) N m)
    (gradient k D v i) = _
  fin_cases i <;> simp only [gradient,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two, Fin.zero_eta, Fin.reduceFinMk, decide_true, decide_false,
    show (1 : Fin 3) ≠ 0 by decide, show (0 : Fin 3) ≠ 1 by decide,
    show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]
  · apply parts <;> simp [fun u => (gradient_read h p u).1]
  · apply parts <;> simp [fun u => (gradient_read h p u).2]
  exact map_smul (complexify (average g f false false N m)) D v

theorem write_gradient (D : ℂ) (v : CPlane m) :
    extension g f m N (gradient 1 D v) =
      gradient k D (complexify (extend g f false false m N) v) := by
  funext i
  change complexify (extend g f (decide (i = 0)) (decide (i = 1)) m N)
    (gradient 1 D v i) = _
  fin_cases i <;> simp only [gradient,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two, Fin.zero_eta, Fin.reduceFinMk, decide_true, decide_false,
    show (1 : Fin 3) ≠ 0 by decide, show (0 : Fin 3) ≠ 1 by decide,
    show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]
  · apply parts <;> simp [fun u => (gradient_write h p u).1]
  · apply parts <;> simp [fun u => (gradient_write h p u).2]
  exact map_smul (complexify (extend g f false false m N)) D v

end KSVacuum.Uneven
