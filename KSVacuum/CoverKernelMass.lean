import KSVacuum.HessianMetric

/-!
# Absolute majorants on arbitrary cover label sets
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Hessian.Cover

variable {X Y : Type} {f g : X → ℝ} {C D : ℝ}

/-- A nonnegative summable majorant with a bound for its total, including infinite sets. -/
structure Mass (f : X → ℝ) (C : ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ f x
  summable : Summable f
  bound : ∑' x, f x ≤ C

namespace Mass

theorem pos (h : Mass f C) : 0 ≤ C := (tsum_nonneg h.nonneg).trans h.bound

theorem mono (h : Mass f C) (p : ∀ x, 0 ≤ g x) (e : ∀ x, g x ≤ f x) :
    Mass g C := by
  have v := Summable.of_nonneg_of_le p e h.summable
  exact ⟨p,v,(v.tsum_le_tsum e h.summable).trans h.bound⟩

theorem cost (h : Mass f C) (e : C ≤ D) : Mass f D :=
  ⟨h.nonneg,h.summable,h.bound.trans e⟩

theorem scale (h : Mass f C) (p : 0 ≤ D) : Mass (fun x => D * f x) (D*C) := by
  refine ⟨fun x => mul_nonneg p (h.nonneg x),h.summable.mul_left _,?_⟩
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left h.bound p

theorem dominates (h : Mass f C) (e : ∀ x, |g x| ≤ f x) :
    Summable g ∧ |∑' x, g x| ≤ C := by
  have a := h.mono (fun x => abs_nonneg (g x)) e
  have u : Summable (fun x => ‖g x‖) := by simpa only [Real.norm_eq_abs] using a.summable
  refine ⟨u.of_norm,?_⟩
  have v := norm_tsum_le_tsum_norm u
  simp only [Real.norm_eq_abs] at v
  exact v.trans a.bound

theorem pairs {b : X → Y → ℝ} (h : Mass f C) (p : 0 ≤ D)
    (v : ∀ x, Mass (b x) D) :
    Mass (fun z : X × Y => f z.1 * b z.1 z.2) (D*C) := by
  let a (z : X × Y) := f z.1 * b z.1 z.2
  have k (z : X × Y) : 0 ≤ a z := mul_nonneg (h.nonneg z.1) ((v z.1).nonneg z.2)
  have u : Mass (fun x => ∑' y, a (x,y)) (D*C) := by
    refine (h.scale p).mono (fun x => tsum_nonneg fun y => k (x,y)) ?_
    intro x
    simp only [a,tsum_mul_left]
    rw [mul_comm D]
    exact mul_le_mul_of_nonneg_left (v x).bound (h.nonneg x)
  have t := (summable_prod_of_nonneg (f := a) k).mpr
    ⟨fun x => (v x).summable.mul_left (f x),u.summable⟩
  exact ⟨k,t,t.tsum_prod.trans_le u.bound⟩

theorem by_second {a : X × Y → ℝ} (h : Mass a C) :
    Mass (fun y => ∑' x, a (x,y)) C := by
  have v := h.summable.prod_symm
  have e := (summable_prod_of_nonneg (f := fun z : Y × X => a (z.2,z.1))
    (fun _ => h.nonneg _)).mp v
  refine ⟨fun y => tsum_nonneg (fun x => h.nonneg (x,y)),e.2,?_⟩
  have b : Summable (Function.uncurry (fun x y => a (x,y))) := h.summable
  rw [b.tsum_comm,← h.summable.tsum_prod]
  exact h.bound

end Mass

end KSVacuum.Hessian.Cover
