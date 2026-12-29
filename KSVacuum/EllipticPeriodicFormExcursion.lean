import KSVacuum.EllipticPeriodicFormRoute

/-!
# The difference of the regular average and the anchor is the integral of a gradient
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

variable (h : N ∣ L) (q : M ∣ L) (X : VectorField (Rect T N M) 2)
    (U : Signal (Rect T N M) 2) (t₀ : ZMod T)
variable (w : g.Repeats m N) (p : f.Repeats l M) (P : Routes g f T m l L)

def constantPlane (L : ℕ) (a : ℂ) : Nodes L := WithLp.toLp 2 (fun _ => a)

omit [NeZero L] in
theorem constant_probe (g f : AxisMap k) (a : ℂ) (x y : ℤ) :
    probe g f L false false x y (constantPlane L a) = (k:ℂ)*a := by
  let : NeZero k := ⟨by have := g.large; omega⟩
  have s (g : AxisMap k) (x : ℤ) (v : ℝ) : g.sample false (fun _ => v) x = v :=
    avg_const (ι := Draw k) v
  change (k:ℂ) * readC g f false false (fun _ _ => a) x y = _
  simp only [readC,readR,s,Complex.eta]

omit [NeZero N] [NeZero M] [NeZero L] in
include w p in
theorem probe_mean (z : Rect T m l) :
    probe g f L false false z.2.1.val z.2.2.val (potentialAt h q U z.1) =
      scalarMean g f m l U z := by
  have a : Walk.periodic (potentialAt h q U z.1) = slice (Energy.quotient T N M) U z.1.val := by
    funext x y
    change U (z.1,projection h q (x,y)) = U (((z.1.val:ℤ):ZMod T),x,y)
    rw [project_int,Int.cast_natCast,ZMod.natCast_zmod_val]
  change (k:ℂ) * readC g f false false (Walk.periodic _) _ _ = _
  rw [a,mean_at w p]
  simp only [Int.cast_natCast,ZMod.natCast_zmod_val]

def paths (P : Routes g f T m l L) (z : Rect T m l) (V : Fields L) : Nodes L :=
  WithLp.toLp 2 fun y => (P z y).integral V

def excursion (h : N ∣ L) (q : M ∣ L) (P : Routes g f T m l L)
    (X : VectorField (Rect T N M) 2) (z : Rect T m l) :=
  probe g f L false false z.2.1.val z.2.2.val (paths P z (drawn h q X z.1))

omit [NeZero N] [NeZero M] [NeZero L] [NeZero T] [NeZero m] [NeZero l] in
theorem excursion_add (Y : VectorField (Rect T N M) 2) :
    excursion h q P (X+Y) = excursion h q P X + excursion h q P Y := by
  funext z
  rw [Pi.add_apply,excursion,excursion,excursion,← map_add]
  apply congrArg
  ext y
  exact map_add (P z y).integral (drawn h q X z.1) (drawn h q Y z.1)

omit [NeZero N] [NeZero M] [NeZero L] in
include w p in
theorem excursion_exact :
    excursion h q P (exactForm (rectFrame T N M) k U) =
      scalarMean g f m l U - rootValues g f m l U := by
  funext z
  let v := potentialAt h q U z.1
  have a : paths P z (drawn h q (exactForm (rectFrame T N M) k U) z.1) =
      v - constantPlane L (U (z.1,anchorAt g f N M z.2)) := by
    rw [drawn_exact]
    ext y
    refine ((P z y).exact_integral v (potentialAt h q U (z.1+1))).trans ?_
    change v y - U (z.1,projection h q (root g f L z.2)) = v y - U (z.1,anchorAt g f N M z.2)
    rw [project_root]
  rw [excursion,a,map_sub,constant_probe]
  exact congrArg (· - (k:ℂ)*U (z.1,anchorAt g f N M z.2)) (probe_mean h q U w p z)

end Forms

end PeriodicGrid

end KSVacuum.Uneven.Slab.Elliptic
