import KSVacuum.PencilLower

/-!
# Entrywise decay with the full spectral denominator
-/

noncomputable section
open Finset Real
namespace KSVacuum.Hessian
open Cube.Matrix Matrix

variable {I J : Type} [Fintype I] [Fintype J]
variable {α C c η M a b L U V B : ℝ} {k : ℕ}

variable {H K : Mat I} {G : Grid I}
variable [DecidableEq I]

omit [DecidableEq I] in
theorem posdef (h : Lower H c) (hc : 0 < c) (s : H.IsHermitian) : H.PosDef := by
  apply PosDef.of_dotProduct_mulVec_pos s
  intro x hx
  obtain ⟨i,u⟩ := Function.ne_iff.mp hx
  have t : 0 < ∑ j, (x j)^2 :=
    sum_pos' (fun j _ => sq_nonneg _) ⟨i,mem_univ _,sq_pos_of_ne_zero u⟩
  rw [star_trivial]
  exact (mul_pos hc t).trans_le (h x)

theorem unit (h : Lower H c) (hc : 0 < c) : IsUnit H.det := by
  rw [← Matrix.isUnit_iff_isUnit_det,← Matrix.mulVec_injective_iff_isUnit]
  intro x y e
  have l : act H (x-y) = 0 := by
    change H *ᵥ (x-y) = 0
    rw [mulVec_sub,e,sub_self]
  apply sub_eq_zero.mp
  by_contra u
  obtain ⟨i,v⟩ := Function.ne_iff.mp u
  have t : 0 < ∑ j, ((x-y) j)^2 :=
    sum_pos' (fun j _ => sq_nonneg _) ⟨i,mem_univ _,sq_pos_of_ne_zero v⟩
  have q := (mul_pos hc t).trans_le (h (x-y))
  simp [l] at q

theorem inverse_entry (h : Lower H c) (hc : 0 < c)
    {w : I → ℝ} (i j : I) (hw : w i = 0)
    (he : Lower (conjugate H w) (c/2)) :
    |H⁻¹ i j| ≤ 2*exp (w j)/c := by
  have e (k : I) : act H (fun r => H⁻¹ r j) k = if k = j then 1 else 0 := by
    change (H*H⁻¹) k j = _
    rw [mul_nonsing_inv H (unit h hc),Matrix.one_apply]
  apply response i hw hc he (x:=fun r => H⁻¹ r j) (exp_pos _).le
  simp [e,mul_ite,ite_pow]

theorem Localized.entry (h : Localized G α c M H) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp : 0 < a*c+b) (i j : I) :
    |(pencil H a b)⁻¹ i j| ≤ 2/(a*c+b) * exp (-decay α c M*G.d i j) := by
  rw [div_mul_eq_mul_div]
  exact inverse_entry (H:=pencil H a b) (c:=a*c+b) (w:=fun k => -decay α c M*G.d i k)
    (pencil_lower h.positive ha b) hp i j
    (by rw [G.zero,mul_zero]) (h.pencil_weighted ha hb i)

end KSVacuum.Hessian
