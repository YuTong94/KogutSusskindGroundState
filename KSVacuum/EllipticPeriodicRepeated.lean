import KSVacuum.EllipticReadback

/-!
# Repeated output cycles preserve the exact difference and stencil bounds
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

omit [NeZero m] [NeZero N] in
theorem cycle_gradient (h : g.Repeats m N) (p : m ∣ o) :
    ReadsGradient g o N := by
  have z (u : ZMod N → ℝ) : cycle (g.read false N o u) = g.M (cycle u) := by
    obtain ⟨d,rfl⟩ := p
    have e := (h.M_period (cycle_period u)).nat_mul d
    rw [mul_comm,← Nat.cast_mul] at e
    funext i
    exact reduce_cycle e i
  intro u
  funext j
  change g.L (cycle (diff k u)) j.val = _
  rw [diff_cycle,g.gradient,← z,delta]
  simp [cycle,diff]

omit [NeZero o] in
theorem axis_entry (h : g.Repeats m N) (w : ColumnMass g m N)
    (e : Bool) (x : ZMod N) (j : ZMod o) :
    (k:ℝ) * kernel1 g e j x ≤ 1 := by
  have v : kernel1 g e j x = kernel1 g e (j.val:ZMod m) x := by
    have b := congrFun (h.cover_read e (Pi.single x 1)) (j.val:ℤ)
    rw [cycle,Int.cast_natCast] at b
    exact b.symm
  rw [v]
  exact le_trans (mul_le_mul_of_nonneg_left (single_le_sum
    (f := fun y => kernel1 g e y x) (fun _ _ => kernel1_nonneg ..) (mem_univ _))
    (Nat.cast_nonneg _)) (w e x)

omit [NeZero o] in
theorem repeated_entry (h : g.Repeats m N) (q : f.Repeats l N)
    (w : ColumnMass g m N) (u : ColumnMass f l N)
    (a b : Bool) (x : Site N) (j : Site o) :
    (k:ℝ) * kernel2 g f a b j x ≤ 1 := by
  rw [kernel2,show (k:ℝ) * (k * (kernel1 g a j.1 x.1 * kernel1 f b j.2 x.2)) =
    (k * kernel1 g a j.1 x.1) * (k * kernel1 f b j.2 x.2) by ring]
  exact (mul_le_of_le_one_left (mul_nonneg (Nat.cast_nonneg _) (kernel1_nonneg ..))
    (axis_entry h w a x.1 j.1)).trans (axis_entry q u b x.2 j.2)

def repeatedRead (h : g.Repeats m N) (q : f.Repeats l N)
    (w : ColumnMass g m N) (u : ColumnMass f l N)
    (a : m ∣ o) (b : l ∣ o) : Readback k N o :=
  Readback.axes (cycle_gradient h a) (cycle_gradient q b) (repeated_entry h q w u)

end PeriodicGrid

end KSVacuum.Uneven.Slab.Elliptic
