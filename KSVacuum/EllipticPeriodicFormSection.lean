import KSVacuum.EllipticPeriodicFormKernel

/-!
# Evaluation on one fine representative per rectangular site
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

def pick (g f : AxisMap k) (m l L : ℕ) (z : Plane N M) :=
  near g f L (inCell g f m l z) z

omit [NeZero N] [NeZero M] [NeZero L] in
theorem pick_eq (h : N ∣ L) (q : M ∣ L) (g f : AxisMap k) (m l : ℕ) (z : Plane N M) :
    projection h q (pick g f m l L z) = z := project_near h q _ _ _ _

omit [NeZero N] [NeZero M] [NeZero L] in
theorem pick_inj (h : N ∣ L) (q : M ∣ L) (g f : AxisMap k) (m l : ℕ) :
    Function.Injective (pick (N := N) (M := M) g f m l L) :=
  Function.LeftInverse.injective (pick_eq h q g f m l)

omit [NeZero N] [NeZero M] in
theorem invariant_projection {v : Nodes L} (e : Invariant h q v) {x y : Site L}
    (a : projection h q x = projection h q y) : v x = v y := by
  have b : x-y ∈ copies h q := (mem_copies h q _).mpr (by rw [map_sub,a,sub_self])
  simpa using invariant_at h q e y (x-y) b

theorem probe_formula (w : g.Repeats m N) (p : f.Repeats l M) (a b : Bool)
    (x y : ℤ) {v : Nodes L} (e : Invariant h q v) :
    probe g f L a b x y v =
      ∑ z : Plane N M, (kernel g f a b ((x:ZMod m),(y:ZMod l)) z:ℂ) * v (pick g f m l L z) := by
  have t : Walk.periodic v = fun i j : ℤ => v (pick g f m l L ((i:ZMod N),(j:ZMod M))) := by
    funext i j
    exact invariant_projection e ((project_int h q _ _).trans (pick_eq h q _ _ _ _ _).symm)
  change (k:ℂ) * readC g f a b (Walk.periodic v) x y = _
  rw [t]
  exact rectangular_complex w p a b x y (fun z => v (pick g f m l L z))

end Forms

end PeriodicGrid

end KSVacuum.Uneven.Slab.Elliptic
