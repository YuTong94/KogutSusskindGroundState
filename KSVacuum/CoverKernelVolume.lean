import KSVacuum.CoverKernelSheets

/-!
# Uniform growth on arbitrary finite sections of the infinite cover
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Hessian.Cover

namespace Sheets

variable {I : Type} {n m l r : ℕ}


theorem point_reduces (p : I → Grid.Sites n m l) (x : Lift I) :
    (((point p x).1 : ZMod n), ((point p x).2.1 : ZMod m), ((point p x).2.2 : ZMod l)) = p x.1 := by
  simp [point,reduction]

variable [NeZero n] [NeZero m] [NeZero l]

theorem coordinate_injective (x : ZMod n) : Function.Injective (coordinate x) := by
  intro u v h
  by_contra e
  have b := line_distance x e
  rw [h,line.self] at b
  exact (NeZero.ne n) (Nat.eq_zero_of_le_zero b)

theorem encoding (p : I → Grid.Sites n m l) (code : I → Fin r)
    (e : Function.Injective (fun i => (p i,code i))) :
    Function.Injective (fun x : Lift I => (point p x,code x.1)) := by
  rintro ⟨i,u,v,w⟩ ⟨j,x,y,z⟩ h
  obtain ⟨a,c⟩ := Prod.mk.inj h
  have ij : i = j := by
    apply e
    refine Prod.ext ?_ c
    change p i = p j
    rw [← point_reduces p (i,u,v,w),← point_reduces p (j,x,y,z),a]
  subst j
  obtain ⟨b,d⟩ := Prod.mk.inj a
  obtain ⟨g,f⟩ := Prod.mk.inj d
  exact Prod.ext rfl (Prod.ext (coordinate_injective _ b)
    (Prod.ext (coordinate_injective _ g) (coordinate_injective _ f)))

def cube (t : ℕ) : Finset Sheet :=
  let a := Icc (-(t:ℤ)) (t:ℤ)
  a ×ˢ (a ×ˢ a)

theorem in_cube {x y : Sheet} {t : ℕ} (h : lattice.dist x y = t) :
    x-y ∈ cube t := by
  change max (x.1-y.1).natAbs (max (x.2.1-y.2.1).natAbs (x.2.2-y.2.2).natAbs) = t at h
  simp only [cube,mem_product,mem_Icc,Prod.fst_sub,Prod.snd_sub]
  omega

theorem count_cube (t : ℕ) : ((cube t).card:ℝ) ≤ 8*(1+t:ℝ)^3 := by
  have a : (Icc (-(t:ℤ)) (t:ℤ)).card = 2*t+1 := by rw [Int.card_Icc]; omega
  simp only [cube,card_product,a]
  push_cast
  calc
    _ = (2*(t:ℝ)+1)^3 := by ring
    _ ≤ (2*(1+(t:ℝ)))^3 := by gcongr; linarith
    _ = _ := by ring

theorem growth (p : I → Grid.Sites n m l) (code : I → Fin r)
    (e : Function.Injective (fun i => (p i,code i))) (s : Finset (Lift I)) :
    (localGrid (grid p) s).Growth (r*8) 3 := by
  intro i t
  have b : (univ.filter (fun j : s => (localGrid (grid p) s).dist i j = t)).card ≤
      (cube t ×ˢ (univ : Finset (Fin r))).card := by
    refine card_le_card_of_injOn (fun j : s => (point p i - point p j,code j.val.1)) ?_ ?_
    · intro j h
      exact mem_product.mpr ⟨in_cube (mem_filter.mp h).2,mem_univ _⟩
    intro j _ k _ eq
    obtain ⟨a,c⟩ := Prod.mk.inj eq
    have u : point p j = point p k := by
      simpa only [sub_sub_cancel] using congrArg (fun x => point p i - x) a
    exact Subtype.ext (encoding p code e (Prod.ext u c))
  rw [card_product,card_univ,Fintype.card_fin,mul_comm] at b
  rw [mul_assoc]
  exact (Nat.cast_le.mpr b).trans (by
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (count_cube t) (Nat.cast_nonneg _))

end Sheets

end KSVacuum.Hessian.Cover
