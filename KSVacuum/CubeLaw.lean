import KSVacuum.CubeBranches

/-!
# Product Haar disintegration on the concrete cube forest
-/

noncomputable section
open MeasureTheory MeasureTheory.Measure
namespace KSVacuum.Haar.Forest.Cube
variable {C : Type} {n : ℕ} (black : C → Bool) (next : C → C)
open scoped Classical
variable (flip : ∀ c, black c = true → black (next c) = false)
variable [Fintype C] {G : Type} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
  (ν : Measure G) [IsProbabilityMeasure ν] [IsInvInvariant ν]

def oriented (U : Link C n → G) (i : Internal black next flip n) :=
  if black i.val.1 then U (branch black next flip i) else (U (branch black next flip i))⁻¹

omit [MeasurableMul₂ G] in
theorem raw (n : ℕ) :
    MeasurePreserving (fun U : Link C n → G =>
        (oriented black next flip U,fun j : Rest black next flip n => U j.val))
      (product ν (Link C n))
      ((product ν (Internal black next flip n)).prod (product ν (Rest black next flip n))) := by
  let e : Internal black next flip n ≃ {s : Link C n // used black next flip s} :=
    Equiv.ofInjective _ (branch_inj black next flip)
  have a := measurePreserving_piEquivPiSubtypeProd (fun _ : Link C n => ν) (used black next flip)
  have b := (measurePreserving_piCongrLeft (fun _ => ν) e).symm
    (MeasurableEquiv.piCongrLeft (fun _ => G) e)
  have f (i : Internal black next flip n) :
      MeasurePreserving (fun z : G => if black i.val.1 then z else z⁻¹) ν ν := by
    by_cases q : black i.val.1 = true
    · simp only [q,↓reduceIte]
      exact MeasurePreserving.id ν
    simp only [q,Bool.false_eq_true,↓reduceIte]
    exact measurePreserving_inv ν
  exact (((measurePreserving_pi _ _ f).comp b).prod (MeasurePreserving.id _)).comp a

variable [IsMulLeftInvariant ν] [IsMulRightInvariant ν] (yNext zNext : C → C)

def disassemble (U : Link C n → G) :=
  let t := forest black next flip n
  let u := oriented black next flip U
  (t.extract u,t.fix (fun j : Rest black next flip n => j.val.1)
    (fun j => tip next yNext zNext j.val) u (fun j => U j.val))

theorem joint (n : ℕ) :
    MeasurePreserving (disassemble black next flip yNext zNext (n := n))
      (product ν (Link C n))
      ((product ν (Internal black next flip n)).prod (product ν (Rest black next flip n))) :=
  ((forest black next flip n).joint ν (3*n) (height_bound black)
    (fun j : Rest black next flip n => j.val.1)
    (fun j => tip next yNext zNext j.val)).comp (raw black next flip ν n)

end KSVacuum.Haar.Forest.Cube
