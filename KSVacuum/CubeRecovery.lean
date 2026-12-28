import KSVacuum.CubeFixing

/-!
# Arbitrary off-forest links and internal gauges are recovered pointwise
-/

noncomputable section
open MeasureTheory MeasureTheory.Measure
namespace KSVacuum.Haar.Forest.Cube
variable {C : Type} {n : ℕ} (black : C → Bool) (next : C → C)
open scoped Classical
variable (flip : ∀ c, black c = true → black (next c) = false)
variable {G : Type} [Group G] (yNext zNext : C → C)

theorem restore_branch (z : (Internal black next flip n → G) × (Rest black next flip n → G))
    (i : Internal black next flip n) :
    let g := (forest black next flip n).extend z.1
    oriented black next flip (restore black next flip yNext zNext z) i =
      g i.val * (g (parent black next i.val))⁻¹ := by
  have h := ends black next flip yNext zNext i
  have v : used black next flip (branch black next flip i) := ⟨_,rfl⟩
  by_cases q : black i.val.1 = true <;>
    simp [q,Prod.mk.injEq] at h <;> simp [oriented,restore,q,v,h.1,h.2]

theorem restore_gauge (z : (Internal black next flip n → G) × (Rest black next flip n → G))
    (v : Site C n) :
    let t := forest black next flip n
    t.gauge (oriented black next flip (restore black next flip yNext zNext z)) v =
      t.extend z.1 v := by
  let t := forest black next flip n
  let u := oriented black next flip (restore black next flip yNext zNext z)
  change t.gauge u v = t.extend z.1 v
  induction v using (measure t.d).wf.induction with
  | h v ih =>
    by_cases q : t.d v = 0
    · rw [Tree.at_root _ _ _ q]
      simp [Tree.extend,q]
    let i : t.Inside := ⟨v,q⟩
    have p := t.at_step u i
    rw [ih _ (t.drop v q)] at p
    have a : u i = t.extend z.1 v * (t.extend z.1 (t.p v))⁻¹ :=
      restore_branch black next flip yNext zNext z i
    rw [a] at p
    exact p.trans (inv_mul_cancel_right _ _)

theorem recover (z : (Internal black next flip n → G) × (Rest black next flip n → G)) :
    disassemble black next flip yNext zNext (restore black next flip yNext zNext z) = z := by
  apply Prod.ext
  · funext i
    exact (restore_gauge black next flip yNext zNext z i.val).trans (by
      rw [Tree.extend,dite_eq_left i.property])
  funext j
  simp only [disassemble,Tree.fix,restore_gauge]
  rw [restore,dite_eq_right j.property]
  simp [← mul_assoc]

def decompose (n : ℕ) : (Link C n → G) ≃
    ((Internal black next flip n → G) × (Rest black next flip n → G)) where
  toFun := disassemble black next flip yNext zNext
  invFun := restore black next flip yNext zNext
  left_inv := undo black next flip yNext zNext
  right_inv := recover black next flip yNext zNext

end KSVacuum.Haar.Forest.Cube
