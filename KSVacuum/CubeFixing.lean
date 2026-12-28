import KSVacuum.CubeLaw

/-!
# Every forest link becomes the identity, and reconstruction uses its endpoints
-/

noncomputable section
open MeasureTheory MeasureTheory.Measure
namespace KSVacuum.Haar.Forest.Cube
variable {C : Type} {n : ℕ} (black : C → Bool) (next : C → C)
open scoped Classical
variable (flip : ∀ c, black c = true → black (next c) = false)
variable {G : Type} [Group G] (yNext zNext : C → C)

theorem ends (i : Internal black next flip n) :
    let e := branch black next flip i
    let p := parent black next i.val
    (e.1,tip next yNext zNext e) = if black i.val.1 then (i.val,p) else (p,i.val) := by
  have v := endpoints black next yNext zNext i.val (mt (zero black _).mpr i.property)
  have h : parent black next i.val ≠ i.val := by
    intro a
    have b := lower black next flip i.val i.property
    rw [a] at b
    exact Nat.lt_irrefl _ b
  dsimp only [branch] at v ⊢
  by_cases q : black i.val.1 = true
  · simp [edge,q,h.symm] at v ⊢
    exact v
  simp [edge,q,h] at v ⊢
  exact v

def fixed (U : Link C n → G) (e : Link C n) :=
  let g := (forest black next flip n).gauge (oriented black next flip U)
  (g e.1)⁻¹ * U e * g (tip next yNext zNext e)

theorem identity (U : Link C n → G) (i : Internal black next flip n) :
    fixed black next flip yNext zNext U (branch black next flip i) = 1 := by
  let t := forest black next flip n
  let u := oriented black next flip U
  have l := ends black next flip yNext zNext i
  have q := t.inverse_formula u i
  change t.gauge u i.val * (t.gauge u (parent black next i.val))⁻¹ =
    (if black i.val.1 then U (branch black next flip i) else (U (branch black next flip i))⁻¹) at q
  let e := branch black next flip i
  change (t.gauge u e.1)⁻¹ * U e * t.gauge u (tip next yNext zNext e) = 1
  by_cases h : black i.val.1 = true
  · simp only [h,↓reduceIte,Prod.mk.injEq] at l q
    dsimp only [e]
    rw [l.1,l.2,← q,inv_mul_cancel_left,inv_mul_cancel]
  simp only [h,Bool.false_eq_true,↓reduceIte,Prod.mk.injEq] at l q
  have w := congrArg Inv.inv q
  rw [mul_inv_rev,inv_inv,inv_inv] at w
  dsimp only [e]
  rw [l.1,l.2,← w,inv_mul_cancel_left,inv_mul_cancel]

def restore (z : (Internal black next flip n → G) × (Rest black next flip n → G)) (e : Link C n) :=
  let g := (forest black next flip n).extend z.1
  g e.1 * (if h : used black next flip e then 1 else z.2 ⟨e,h⟩) *
    (g (tip next yNext zNext e))⁻¹

theorem undo (U : Link C n → G) :
    restore black next flip yNext zNext (disassemble black next flip yNext zNext U) = U := by
  let t := forest black next flip n
  let u := oriented black next flip U
  let z := disassemble black next flip yNext zNext U
  have g (v : Site C n) : t.extend z.1 v = t.gauge u v := by
    unfold Tree.extend
    split
    · rfl
    next h => exact (t.at_root u v (not_ne_iff.mp h)).symm
  funext e
  have h : (if q : used black next flip e then 1 else z.2 ⟨e,q⟩) =
      fixed black next flip yNext zNext U e := by
    split
    · next he =>
        obtain ⟨i,rfl⟩ := he
        exact (identity black next flip yNext zNext U i).symm
    rfl
  change t.extend z.1 e.1 * _ * (t.extend z.1 (tip next yNext zNext e))⁻¹ = U e
  rw [g,g,h]
  change t.gauge u e.1 * ((t.gauge u e.1)⁻¹ * U e * t.gauge u _) * _ = U e
  rw [← mul_assoc, mul_inv_cancel_left,mul_inv_cancel_right]

end KSVacuum.Haar.Forest.Cube
