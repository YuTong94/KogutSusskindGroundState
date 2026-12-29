import KSVacuum.EllipticBlockIterated

/-!
# Intermediate minimizing fields themselves have the predicted plaquette curls
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open MeasureTheory Filter LinearMap
open scoped InnerProductSpace ComplexConjugate
variable {k r p m l N T : ℕ} [NeZero T] [NeZero p] [NeZero N] [NeZero m] [NeZero l]
  {c B : ℝ} {t : Fin T} {j : ℕ} {i : Fin 3}
  {g f : AxisMap k} {u v : AxisMap r} {a b : AxisMap p}
  {Q U : Slice N}
namespace Blocking
open SplitTime

variable {F : (Fin (T*p) → Slice N) → Fin (T*p) → Fields l}
  {H : (Fin T → Slice l) → Fin T → Fields m} {Y : Fin T → Fields m}
  {Z : Fin (T*p) → Fields l} {V : Fin (T*p) → Slice N}
  (w : Level k r (p:ℝ)⁻¹) (hc : 0 < c)
  (h : g.Regular m N) (h' : f.Regular m N) (e : scale c ≤ B)
  (x : u.Regular l N) (y : v.Regular l N)
  (i₀ : Cascade g u a) (i₁ : Cascade f v b)
  (d₀ : a.Regular m l) (d₁ : b.Regular m l)
  (hf : Compatible r F (reads u v l)) (hh : Compatible p H (reads a b m))
variable (mx : ColumnMass u l N) (my : ColumnMass v l N)

theorem identity_level (u : AxisMap r) : Level r r 1 := ⟨u.large,le_rfl,mul_one _⟩

include hc h h' e x y i₀ i₁ d₀ d₁ hh mx my in
theorem Upper.circulations (q : Upper x y hc e H Y Z) (t : Fin T) (hj : j < p) :
    let J := coarseRead x y mx my
    let A := lifted h h' hc e Y
    magneticCurl 1 l (Z (address p t j)) =
      J.spatialFace k c (SplitTime.time p j) (A (-t)) (A (-t-1)) ∧
    ∀ i : Fin 3, i ≠ 2 →
      temporalCurl i (Z (address p t j)) (Z (address p t (j+1))) =
        J.temporalFace k c (p:ℝ)⁻¹ (SplitTime.time p j) i (A (-t)) (A (-t-1)) := by
  let J := coarseRead x y mx my
  have a := q.readings hc h h' e x y i₀ i₁ d₀ d₁ hh J (identity_level u) t j hj
  have hz := (lifted_minimizes x y hc e Z).1
  have z (t : Fin (T*p)) : L u v N l ((lifted x y hc e Z) (-t)).field = Z t :=
    congrFun hz t
  constructor
  · have g := a.1 0 (by simp)
    rw [space,coarse_spatial,z,moment,mul_zero,add_zero] at g
    exact g
  intro i hi
  have g := a.2 i hi 0 le_rfl (by norm_num)
  rw [temporal,coarse_temporal,z,show -address p t j-1 =
    -address p t (j+1) by rw [address_next,neg_add,sub_eq_add_neg],z,moment,mul_zero,add_zero,
    mul_one] at g
  exact g

end Blocking

end KSVacuum.Uneven.Slab.Elliptic
