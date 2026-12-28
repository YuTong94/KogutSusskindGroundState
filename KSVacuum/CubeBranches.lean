import KSVacuum.CubeEdges

/-!
# Distinct forest slots and the number of internal gauges
-/

noncomputable section
open MeasureTheory MeasureTheory.Measure
namespace KSVacuum.Haar.Forest.Cube
variable {C : Type} {n : ℕ} (black : C → Bool) (next : C → C)
open scoped Classical
variable (flip : ∀ c, black c = true → black (next c) = false)

abbrev Internal (n : ℕ) := (forest black next flip n).Inside

def branch (v : Internal black next flip n) : Link C n := edge black next v.val

theorem branch_inj : Function.Injective (branch black next flip (n:=n)) := by
  intro i j e
  have b := lower black next flip i.val i.property
  have d := lower black next flip j.val j.property
  have w := endpoints black next next next i.val (mt (zero black _).mpr i.property)
  have q := endpoints black next next next j.val (mt (zero black _).mpr j.property)
  change edge black next i.val = edge black next j.val at e
  dsimp only at w q
  rw [e] at w
  apply Subtype.ext
  rcases w with ⟨a,c⟩|⟨a,c⟩ <;> rcases q with ⟨g,h⟩|⟨g,h⟩
  · exact a.symm.trans g
  · rw [c.symm.trans h] at b
    rw [g.symm.trans a] at d
    omega
  · rw [a.symm.trans g] at b
    rw [h.symm.trans c] at d
    omega
  exact c.symm.trans h

def used (e : Link C n) := e ∈ Set.range (branch black next flip)

abbrev Rest (n : ℕ) := {e : Link C n // ¬used black next flip e}

theorem stays_free (yNext zNext : C → C) (e : Link C n) (he : reserved black next yNext zNext e) :
    ¬used black next flip e := by
  rintro ⟨i,rfl⟩
  exact avoids black next yNext zNext flip _ (mt (zero black _).mpr i.property) he

variable [Fintype C]

theorem inside_count (hn : 0 < n) :
    Fintype.card (Internal black next flip n) = Fintype.card C * n^3 - Fintype.card C := by
  let e : {v : Site C n // height black v = 0} ≃ C := {
    toFun v := v.val.1
    invFun c := ⟨(c,⟨0,hn⟩,⟨0,hn⟩,⟨0,hn⟩),(zero black _).mpr rfl⟩
    right_inv c := rfl
    left_inv := by
      rintro ⟨⟨c,x,y,z⟩,q⟩
      rw [zero] at q
      change x.val+y.val+z.val = 0 at q
      apply Subtype.ext
      simp only [Prod.mk.injEq,Fin.ext_iff]
      exact ⟨trivial,by omega,by omega,by omega⟩ }
  change Fintype.card {v : Site C n // ¬height black v = 0} = _
  rw [Fintype.card_subtype_compl,Fintype.card_congr e]
  simp [Site,pow_succ,mul_assoc]

theorem rest_count (hn : 0 < n) :
    Fintype.card (Rest black next flip n) = 2 * (Fintype.card C * n^3) + Fintype.card C := by
  let e : Internal black next flip n ≃ {s : Link C n // used black next flip s} :=
    Equiv.ofInjective _ (branch_inj black next flip)
  unfold Rest
  rw [Fintype.card_subtype_compl,← Fintype.card_congr e,inside_count black next flip hn]
  have h : Fintype.card C ≤ Fintype.card C * n^3 :=
    Nat.le_mul_of_pos_right _ (by positivity)
  have l : Fintype.card (Link C n) = Fintype.card C * n^3 * 3 := by
    simp [Link,Site,pow_succ,mul_assoc]
  omega

end KSVacuum.Haar.Forest.Cube
