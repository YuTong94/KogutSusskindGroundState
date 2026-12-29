import KSVacuum.EllipticPeriodicRepeated

/-!
# Intermediate readings for independent periodic words on a common square
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open MeasureTheory Filter LinearMap
open scoped InnerProductSpace ComplexConjugate Topology
variable {n b d k N m L : ℕ} {i j : ℤ}
namespace PeriodicGrid

open Fin.CommRing
variable {T M l : ℕ} [NeZero N] [NeZero T]
  {B c α R t H : ℝ} {a : Fin 3} {S : Fin T → Slice N} {P Q U V : Slice N}
variable {o : ℕ} [NeZero m] [NeZero l] [NeZero o] {g f : AxisMap k}
variable {x y : ℕ} [NeZero x] [NeZero y] [NeZero L] [NeZero M]

omit [NeZero N] [NeZero m] in
theorem tile_word (s : Pattern n) (h : ∀ i : ℤ, s.p (i+b*m) = s.p i + N) (d : ℕ) :
    ∀ i : ℤ, s.p (i+b*(m*d:ℕ)) = s.p i + (N*d:ℕ) := by
  intro i
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.mul_succ,Nat.mul_succ,Nat.cast_add,Nat.cast_add,mul_add,← add_assoc,h,ih,add_assoc]

def rectangularRead (s u : Pattern n) (hb : 0 < b)
    (hs : ∀ i : ℤ, s.p (i+b*m) = s.p i + N)
    (hu : ∀ i : ℤ, u.p (i+b*l) = u.p i + M)
    (ps : N*x = L) (pu : M*y = L)
    (es : m*x ∣ o) (eu : l*y ∣ o) : Readback (b*n) L o :=
  let a : ∀ i : ℤ, s.p (i+b*(m*x:ℕ)) = s.p i + L := ps ▸ tile_word s hs x
  let v : ∀ i : ℤ, u.p (i+b*(l*y:ℕ)) = u.p i + L := pu ▸ tile_word u hu y
  repeatedRead (s.repeats hb a) (u.repeats hb v) (pattern_mass s hb a) (pattern_mass u hb v) es eu

def productRead (s u : Pattern n) (hb : 0 < b)
    (hs : ∀ i : ℤ, s.p (i+b*m) = s.p i + N)
    (hu : ∀ i : ℤ, u.p (i+b*l) = u.p i + M) :
    Readback (b*n) (N*M) (m*M*(l*N)) :=
  rectangularRead s u hb hs hu (rfl : N*M = N*M) (Nat.mul_comm M N)
    (dvd_mul_right _ _) (dvd_mul_left _ _)

end PeriodicGrid

end KSVacuum.Uneven.Slab.Elliptic
