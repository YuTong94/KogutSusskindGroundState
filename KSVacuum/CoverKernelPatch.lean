import KSVacuum.CoverKernelPhysical
import KSVacuum.CoverKernelVolume

/-!
# Finite lifted link supports for unbounded coefficient slots
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Hessian.Cover

namespace Physical
open KSVacuum.Haar KSVacuum.Haar.Forest KSVacuum.Haar.Forest.Rect
open TreeChart TreeChart.Series
open KSVacuum.Uneven.Slab.Elliptic.Exhaustion
open Energy (Lattice)
open Sheets
variable {N M T k d r : ℕ} {α C D R : ℝ}


def vector (x : Site) : Sheet := (x.1.valMinAbs,x.2.1.valMinAbs,x.2.2.valMinAbs)

theorem interval {x y : ZMod 0} (h : Around r x y) :
    (y.valMinAbs - x.valMinAbs).natAbs ≤ r := by
  obtain ⟨a,w,rfl⟩ := h
  rw [signed_add,add_sub_cancel_left]
  exact w

theorem radius {x y : Site} (h : Rect.Near r x y) : lattice.dist (vector y) (vector x) ≤ r :=
  max_le (interval h.east) (max_le (interval h.north) (interval h.time))

structure Patch (x : Site) (r : ℕ) where
  loc : Link
  near : Rect.Near r x loc.1

variable {x : Site}

def encode (e : Patch x r) : ↥(cube r) × Fin 3 :=
  (⟨vector e.loc.1 - vector x,by
    have a := interval e.near.east
    have b := interval e.near.north
    have c := interval e.near.time
    simp only [cube,mem_product,mem_Icc,Prod.fst_sub,Prod.snd_sub,vector]
    omega⟩,e.loc.2)

theorem encode_injective : Function.Injective (encode (x:=x) (r:=r)) := by
  rintro ⟨e,h⟩ ⟨f,g⟩ w
  obtain ⟨a,b⟩ := Prod.mk.inj w
  have t : vector e.1 - vector x = vector f.1 - vector x := congrArg Subtype.val a
  have u : e.1 = f.1 := (show vector e.1 = vector f.1 from sub_left_inj.mp t)
  have l : e = f := Prod.ext u b
  subst f
  rfl

instance (x : Site) (r : ℕ) : Fintype (Patch x r) :=
  Fintype.ofInjective encode encode_injective

theorem count_patch (x : Site) (r : ℕ) :
    (Fintype.card (Patch x r) : ℝ) ≤ 24*(r+1:ℝ)^3 := by
  have a := Fintype.card_le_of_injective encode (encode_injective (x:=x) (r:=r))
  rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_fin] at a
  have b : (Fintype.card (Patch x r) : ℝ) ≤ ↑((cube r).card * 3) := Nat.cast_le.mpr a
  refine b.trans ?_
  rw [Nat.cast_mul,Nat.cast_ofNat]
  refine (mul_le_mul_of_nonneg_right (count_cube r) (by positivity : (0:ℝ) ≤ 3)).trans_eq ?_
  ring

/-- One independent scalar input for each local variable of each lifted link. -/
abbrev Inputs (L : Link → Type) (x : Site) (r : ℕ) :=
  Σ e : Patch x r, L e.loc

variable {L : Link → Type} [∀ e, Fintype (L e)]

theorem count_inputs (h : ∀ e, (Fintype.card (L e) : ℝ) ≤ R) (w : 0 ≤ R)
    (x : Site) (r : ℕ) :
    (Fintype.card (Inputs L x r) : ℝ) ≤ 24*R*(r+1:ℝ)^3 := by
  rw [Fintype.card_sigma,Nat.cast_sum]
  refine (sum_le_sum (s:=univ) (fun (i : Patch x r) _ => h i.loc)).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (count_patch x r) w).trans_eq (by ring)

end Physical

end KSVacuum.Hessian.Cover
