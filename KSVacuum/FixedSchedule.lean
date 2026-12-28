import KSVacuum.AllInputs
import KSVacuum.TaylorReadout

/-!
# A single mathematical schedule for all inputs at fixed box size
-/

noncomputable section
open Filter
namespace KSVacuum.Physical
open Ramp Poly Tensor Simulation Initialization Measurement.Selection
set_option maxRecDepth 8000

variable {N m S p : ℕ} {hm : 1 < m} {X g ε : ℝ}

open AllRatios

structure FixedSchedule (X : ℝ) where
  padding : ℕ
  enclosure : Enclosure X
  scale_bound : ∀ S : ℕ, padding ≤ S → 34816 * D X ≤ (S:ℝ)^4
  convert : ∀ S : ℕ, padding ≤ S → OneConversion S

namespace FixedSchedule

variable (a : FixedSchedule X) (hX : 0 < X) (s : Size N) (p : ℕ)

def size (N p : ℕ) := padded a.padding N p

theorem large : a.padding ≤ a.size N p := by unfold size padded; omega
theorem two : 2 ≤ a.size N p := by unfold size padded; omega
theorem fits : N ≤ a.size N p := by unfold size padded; omega

theorem nonempty : Nonempty (Choice (a.size N p)) := by
  obtain ⟨i,_⟩ := ratio_present (n := 0) (a.two (N := N) p)
  exact ⟨i⟩

def inputs (i : Choice (a.size N p)) : Mixed Bool (Register s.pos (a.size N p)) :=
  Endpoint.replaced (warm s hX (a.two p) (a.fits p) (a.convert _ (a.large p))
    (a.scale_bound _ (a.large p))) (contract _ _ _ _ _ _) i

def result :=
  letI : Nonempty (Choice (a.size N p)) := a.nonempty p
  runTaylor (a.inputs hX s p) p a.enclosure (times _ _ _ _ _)

def Correct (hm : 1 < m) (hX : 0 < X) :=
  ∀ {N : ℕ} (s : Size N) (p : ℕ), ∃ v : States s.pos .full,
    ‖v‖ = 1 ∧ v.val ∈ invariant s.pos ∧
    form s.pos hm .full X 0 v = Variational.first (form s.pos hm .physical X 0) ∧
    (a.result hX s p).Target (band s.pos .full (twiceSpin (a.size N p))).subtypeₗᵢ
      v.val (accuracy p)

theorem of_prepared {g : ℝ} (h : ∀ {N : ℕ} (s : Size N) (p : ℕ),
    Prepared s hX (a.two p) (a.fits p) (a.convert _ (a.large p)) (a.scale_bound _ (a.large p))
      hm g (accuracy p) p) : a.Correct hm hX := by
  intro N s p
  obtain ⟨i,f,hf⟩ := h s p
  refine ⟨f.vacuum,f.unit,f.physical,f.bottom,?_⟩
  exact f.taylor hf (a.inputs hX s p) (fun _ => Mixed.same _ (by norm_num)) a.enclosure
    (times _ _ _ _ _)

end FixedSchedule

end KSVacuum.Physical
