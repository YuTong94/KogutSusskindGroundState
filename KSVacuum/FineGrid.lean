import KSVacuum.TerminalField

/-!
# Spacetime law at the manuscript's first pitch, with uneven spatial intervals

The microscopic time step for the box Hamiltonian is c/N. The number
of steps per retained interval is the product of the integer pitches.
-/

noncomputable section
open MeasureTheory Filter Real
open scoped Quaternion
namespace KSVacuum.Physical
open Haar Weak Oscillator TimeRing
set_option maxHeartbeats 160000

variable {N L M m n k : ℕ} {x c α δ t : ℝ} {hm : 1 < m} {q : Threshold}
  {p : Constants m q c} {g : Split m hm N x}

namespace Microscopic

variable (d : Size N) (g : Split m hm N x) (hx : 0 < x)
  (hδ : 0 < c*g.b/x) (hn : 2 ≤ n)
local notation "R₀" => Sigma.snd (Plan.manuscript m hm N)
local notation "H₀" => Problem.bare (unitBox d hm hx)


def inside := (R₀).factor g.L - 1

theorem clock_eq (hx : 0 < x) (c : ℝ) :
    Projection.duration (inside g) (c/N) = c*g.b/x := by
  have e : (inside g : ℝ) + 1 = ((R₀).factor g.L:ℝ) := by
    exact_mod_cast Nat.sub_add_cancel ((R₀).factor_pos g.L)
  rw [Projection.duration,e,← g.grid.cut.value,Plan.nominal]
  have h := g.pos
  have u : 0 < N := h.trans_le (Plan.inputs_le g.grid.cut.mem)
  field_simp

include hx hδ in
theorem spacing_pos : 0 < c/N := by
  have e := clock_eq g hx c
  rw [← e,Projection.duration] at hδ
  exact pos_of_mul_pos_right hδ (by positivity)

abbrev SampleSpace (g : Split m hm N x) (n : ℕ) := Projection.Fine N n (inside g)

def measure (n : ℕ) : Measure (SampleSpace g n) :=
  Projection.fineLaw (unitBox d hm hx).hN hm hx (le_refl 0) (spacing_pos g hx hδ) n (inside g)

include hn
theorem retained_law :
    MeasurePreserving Prod.fst (measure d g hx hδ n) ((H₀).pathLaw hδ n) := by
  have e := Projection.fine_marginal (unitBox d hm hx).hN hm hx (le_refl 0)
    (spacing_pos g hx hδ) hn (inside g)
  have a : (H₀).pathLaw (Projection.duration_pos (spacing_pos g hx hδ) (inside g)) n =
      (H₀).pathLaw hδ n := by congr 1; exact clock_eq g hx c
  exact a ▸ (show MeasurePreserving Prod.fst (measure d g hx hδ n)
    ((H₀).pathLaw (Projection.duration_pos (spacing_pos g hx hδ) (inside g)) n) from e)

theorem finite : IsFiniteMeasure (measure d g hx hδ n) :=
  Projection.fine_finite (unitBox d hm hx).hN hm hx (le_refl 0)
    (spacing_pos g hx hδ) hn (inside g)

theorem mass :
    (measure d g hx hδ n).real Set.univ = (H₀).spectrum.Z (n*(c*g.b/x)) := by
  rw [measure,Projection.fine_mass _ _ _ _ _ hn,clock_eq g hx]
  rfl

theorem one_plane (ht : 0 < t) (ht' : t = n*(c*g.b/x)) (i : Fin n) :
    MeasurePreserving (fun z => z.1 i) (measure d g hx hδ n) ((H₀).sliceLaw ht) :=
  (show MeasurePreserving (fun z => z i) ((H₀).pathLaw hδ n) ((H₀).sliceLaw ht) from
    ⟨measurable_pi_apply i,(H₀).single_slice ht hδ ht' i⟩).comp (retained_law d g hx hδ hn)

end Microscopic
end KSVacuum.Physical
