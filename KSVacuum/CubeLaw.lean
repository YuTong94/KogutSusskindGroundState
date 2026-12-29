import KSVacuum.CubeBranches
import KSVacuum.ForestHaar

/-!
# Product Haar disintegration on the concrete cube forest
-/

noncomputable section
open MeasureTheory MeasureTheory.Measure
namespace KSVacuum.Haar.Forest.Cube
variable {C : Type} {n : ℕ} (black : C → Bool) (next : C → C)
open scoped Classical
variable (flip : ∀ c, black c = true → black (next c) = false)
section
variable (yNext zNext : C → C)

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

def routing (n : ℕ) : Routing (forest black next flip n) (Link C n) where
  first := Prod.fst
  last := tip next yNext zNext
  branch := branch black next flip
  forward i := black i.val.1
  endpoints := ends black next flip yNext zNext

end

variable [Fintype C] {G : Type} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
  (ν : Measure G) [IsProbabilityMeasure ν] [IsInvInvariant ν]

def oriented (U : Link C n → G) (i : Internal black next flip n) :=
  if black i.val.1 then U (branch black next flip i) else (U (branch black next flip i))⁻¹

omit [MeasurableMul₂ G] in
theorem raw (n : ℕ) :
    MeasurePreserving (fun U : Link C n → G =>
        (oriented black next flip U,fun j : Rest black next flip n => U j.val))
      (product ν (Link C n))
      ((product ν (Internal black next flip n)).prod (product ν (Rest black next flip n))) :=
  (routing black next flip next next n).raw ν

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
  (routing black next flip yNext zNext n).joint ν (3*n) (height_bound black)

end KSVacuum.Haar.Forest.Cube
