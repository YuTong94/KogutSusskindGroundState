import KSVacuum.EllipticCoverEnergyRect

/-!
# Period translations commute with every actual spatial sampling stencil
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open MeasureTheory Filter LinearMap
open scoped InnerProductSpace ComplexConjugate Topology
variable {n b d k N m L : ℕ} {i j : ℤ}
namespace Exhaustion

open scoped ENNReal
namespace Energy

variable {T M l : ℕ} {c B : ℝ} {g f : AxisMap k}

theorem positions (h : g.Repeats m N) (i d : ℤ) (a : Draw k) :
    g.pos (i+d*m) a = g.pos i a + d*N := by
  have w : Function.Periodic (fun z : ℤ => g.pos (i+z*m) a - z*N) 1 := by
    intro z
    simp only [add_mul,one_mul,← add_assoc,h.sample]
    abel
  have b := w.int_mul d 0
  simp only [Int.cast_id,mul_one,zero_add,zero_mul,add_zero,sub_zero] at b
  exact sub_eq_iff_eq_add.mp b

theorem sample_move (h : g.Repeats m N) (i d : ℤ) (e : Bool) (U : ℤ → ℝ) :
    g.sample e (fun x => U (x + d*N)) i = g.sample e U (i+d*m) := by
  cases e
  · simp only [AxisMap.sample,Bool.false_eq_true,↓reduceIte,AxisMap.M,positions h]
  simp only [AxisMap.sample,↓reduceIte,AxisMap.L,add_right_comm i (d*m) 1,
    positions h,segment,add_sub_add_right_eq_sub]
  simp only [add_right_comm (g.pos i _) (d*N)]

theorem read_move (h : g.Repeats m N) (q : f.Repeats l M)
    (i j x y : ℤ) (e a : Bool) (U : PlaneR) :
    readR g f e a (fun z w => U (z+x*N) (w+y*M)) i j =
      readR g f e a U (i+x*m) (j+y*l) := by
  simp only [readR,sample_move q]
  exact sample_move h i x e (fun z => f.sample a (U z) (j+y*l))

theorem spatial_move (h : g.Repeats m N) (q : f.Repeats l M)
    (i j x y : ℤ) (a : Fin 3) (U : PlaneC) :
    spatial g f a (fun z w => U (z+x*N) (w+y*M)) i j =
      spatial g f a U (i+x*m) (j+y*l) := by
  rw [spatial,spatial,readC,readC,
    read_move h q i j x y _ _ (fun z w => (U z w).re),
    read_move h q i j x y _ _ (fun z w => (U z w).im)]

def offset (d : Lattice) (z : Index) : Index :=
  (z.1+d.1,z.2.1,z.2.2+d.2)

theorem read_stride (h : g.Repeats m N) (q : f.Repeats l M) (T : ℕ)
    (d : Lattice) (U : Coeff) (z : Index) :
    read g f (U ∘ offset (stride T N M d)) z = read g f U (offset (stride T m l d) z) :=
  spatial_move h q z.2.2.1 z.2.2.2 d.2.1 d.2.2 z.2.1
    (planeAt U (z.1+d.1*T) z.2.1)

end Energy

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
