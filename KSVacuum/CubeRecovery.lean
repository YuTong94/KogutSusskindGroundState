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
      g i.val * (g (parent black next i.val))⁻¹ :=
  (routing black next flip yNext zNext n).restore_branch z i

theorem restore_gauge (z : (Internal black next flip n → G) × (Rest black next flip n → G))
    (v : Site C n) :
    let t := forest black next flip n
    t.gauge (oriented black next flip (restore black next flip yNext zNext z)) v =
      t.extend z.1 v :=
  (routing black next flip yNext zNext n).restore_gauge z v

theorem recover (z : (Internal black next flip n → G) × (Rest black next flip n → G)) :
    disassemble black next flip yNext zNext (restore black next flip yNext zNext z) = z :=
  (routing black next flip yNext zNext n).coordinates_restore z

def decompose (n : ℕ) : (Link C n → G) ≃
    ((Internal black next flip n → G) × (Rest black next flip n → G)) where
  toFun := disassemble black next flip yNext zNext
  invFun := restore black next flip yNext zNext
  left_inv := undo black next flip yNext zNext
  right_inv := recover black next flip yNext zNext

end KSVacuum.Haar.Forest.Cube
