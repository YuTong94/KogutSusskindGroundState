import KSVacuum.EllipticPeriodicFormGauge

/-!
# One component of a real constrained minimum as a complex variational problem
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open MeasureTheory Filter LinearMap
open scoped InnerProductSpace ComplexConjugate Topology
variable {n b d k N m L : ℕ} {i j : ℤ}
namespace PeriodicGrid

open Exhaustion
open Fin.CommRing
variable {T M l : ℕ} [NeZero N] [NeZero T]
  {B c α R t H : ℝ} {a : Fin 3} {S : Fin T → Slice N} {P Q U V : Slice N}
open Exhaustion.Energy
variable [NeZero M] [NeZero L] (h : N ∣ L) (q : M ∣ L)
variable {X Y : VectorField (Rect T N M) 2} {g f : AxisMap k}
variable {h : N ∣ L} {q : M ∣ L} {A : RectPath h q k c Y}
  [NeZero m] [NeZero l] {W : VectorField (Rect T m l) 2}
namespace Forms

variable {r s u : ℕ} [NeZero r] [NeZero s] [NeZero u]

/-- Spatial readout and time compression of one channel. Both the feasibility
constraint and the comparison are taken modulo periodic gradients. -/
structure ChannelLeast (D : Columns g f T m l N M c)
    (upper : Data T m l → Coeff) (F : Data r s u) (G : Data T m l) : Prop where
  read : GaugeEq r s u (upper G) (prescribed F)
  least : ∀ H, GaugeEq r s u (upper H) (prescribed F) → D.amount G ≤ D.amount H

omit [NeZero N] [NeZero M] [NeZero T] in
theorem ChannelLeast.split (D : Columns g f T m l N M c)
    (upper : Data T m l → Coeff) (F : Fin 3 → Data r s u) (G : Fin 3 → Data T m l)
    (e : ∀ a, GaugeEq r s u (upper (G a)) (prescribed (F a)))
    (p : ∀ H : Fin 3 → Data T m l,
      (∀ a, GaugeEq r s u (upper (H a)) (prescribed (F a))) →
      ∑ a, D.amount (G a) ≤ ∑ a, D.amount (H a)) (a : Fin 3) :
    ChannelLeast D upper (F a) (G a) := by
  refine ⟨e a,fun J v => ?_⟩
  let H := fun i : Fin 3 => if i = a then J else G i
  have w := p H (by
    intro i
    by_cases h : i = a
    · subst i
      simpa [H] using v
    · simpa [H,h] using e i)
  have h : (∑ i ∈ univ.erase a, D.amount (H i)) = ∑ i ∈ univ.erase a, D.amount (G i) :=
    sum_congr rfl fun i hi => by simp [H,(mem_erase.mp hi).1]
  rw [← add_sum_erase _ _ (mem_univ a),← add_sum_erase _ (fun i => D.amount (H i)) (mem_univ a),
    h,add_le_add_iff_right] at w
  simpa [H] using w

end Forms

end PeriodicGrid

end KSVacuum.Uneven.Slab.Elliptic
