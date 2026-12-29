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

def fixed (U : Link C n → G) (e : Link C n) :=
  let g := (forest black next flip n).gauge (oriented black next flip U)
  (g e.1)⁻¹ * U e * g (tip next yNext zNext e)

theorem identity (U : Link C n → G) (i : Internal black next flip n) :
    fixed black next flip yNext zNext U (branch black next flip i) = 1 :=
  (routing black next flip yNext zNext n).identity U i

def restore (z : (Internal black next flip n → G) × (Rest black next flip n → G)) (e : Link C n) :=
  let g := (forest black next flip n).extend z.1
  g e.1 * (if h : used black next flip e then 1 else z.2 ⟨e,h⟩) *
    (g (tip next yNext zNext e))⁻¹

theorem undo (U : Link C n → G) :
    restore black next flip yNext zNext (disassemble black next flip yNext zNext U) = U :=
  (routing black next flip yNext zNext n).restore_coordinates U

end KSVacuum.Haar.Forest.Cube
