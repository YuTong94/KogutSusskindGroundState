import KSVacuum.EllipticCoverEnergyTranslate

/-!
# The rectangular periodization has exactly one pulse, including at period one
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

theorem row_hasSum {I : Type} {U : I → PlaneR} {V : PlaneR}
    (g f : AxisMap k) (a b : Bool) (i j : ℤ)
    (h : ∀ x y, HasSum (fun d => U d x y) (V x y)) :
    HasSum (fun d => readR g f a b (U d) i j) (readR g f a b V i j) :=
  sample_sum g a i (u := fun d x => f.sample b (U d x) j)
    (fun x => sample_sum f b j (u := fun d => U d x) (h x))

theorem read_hasSum {I : Type} {U : I → Coeff} {V : Coeff} (g f : AxisMap k)
    (h : ∀ z, HasSum (fun d => U d z) (V z)) (z : Index) :
    HasSum (fun d => read g f (U d) z) (read g f V z) := by
  obtain ⟨t,a,i,j⟩ := z
  unfold read spatial
  apply HasSum.mul_left
  rw [Complex.hasSum_iff]
  exact ⟨row_hasSum (U := fun d x y => (U d (t,a,x,y)).re) g f _ _ i j
    (fun x y => Complex.hasSum_re (h (t,a,x,y))),
    row_hasSum (U := fun d x y => (U d (t,a,x,y)).im) g f _ _ i j
    (fun x y => Complex.hasSum_im (h (t,a,x,y)))⟩

def pointPulse (T m l : ℕ) (a : Fin 3) : Coeff :=
  fun z => if z.2.1 = a ∧ quotient T m l (z.1,z.2.2) = 0 then 1 else 0

variable [NeZero T] [NeZero m] [NeZero l]

theorem pulse_sum (a : Fin 3) (z : Index) :
    HasSum (fun d => unitAt a (offset (stride T m l d) z)) (pointPulse T m l a z) := by
  have q (d : Lattice) :
      offset (stride T m l d) z = (0,a,0,0) ↔
        z.2.1 = a ∧ (z.1,z.2.2) + stride T m l d = 0 := by
    simp only [offset,Prod.mk.injEq]
    exact ⟨fun h => ⟨h.2.1,Prod.ext h.1 h.2.2⟩,
      fun h => ⟨congrArg Prod.fst h.2,h.1,congrArg Prod.snd h.2⟩⟩
  unfold unitAt pointPulse
  split
  next e =>
    obtain ⟨d,u⟩ := (translate_iff T m l (z.1,z.2.2) 0).mp
      (by rw [map_zero,e.2])
    refine (hasSum_ite_eq d (1:ℂ)).congr_fun fun j => ?_
    have h : offset (stride T m l j) z = (0,a,0,0) ↔ j = d :=
      (q j).trans ⟨fun w => stride_inj (z.1,z.2.2) (w.2.trans u.symm),
        by rintro rfl; exact ⟨e.1,u⟩⟩
    simp only [h]
  next e =>
    refine hasSum_zero.congr_fun fun d => ite_eq_right ?_
    intro h
    obtain ⟨r,s⟩ := (q d).mp h
    exact e ⟨r,((translate_iff T m l (z.1,z.2.2) 0).mpr ⟨d,s⟩).symm.trans (map_zero _)⟩

variable [NeZero N] [NeZero M]

theorem descend_read (h : g.Repeats m N) (q : f.Repeats l M)
    {a : Fin 3} {X : VectorField Lattice 1} (u : read g f (flat X) = unitAt a) :
    read g f (inflate (quotient T N M) (descend (quotient T N M) X)) = pointPulse T m l a := by
  have s (z : Index) :
      HasSum (fun d => (flat X ∘ offset (stride T N M d)) z)
        (inflate (quotient T N M) (descend (quotient T N M) X) z) :=
    fiber (X z.2.1) (z.1,z.2.2)
  funext z
  refine (read_hasSum g f s z).unique ?_
  refine (pulse_sum a z).congr_fun fun d => ?_
  rw [read_stride h q,u]

end Energy

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
