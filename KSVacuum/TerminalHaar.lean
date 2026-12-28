import KSVacuum.PhysicalObservation
import KSVacuum.ExperimentGap

/-!
# Haar variables on the terminal space-time lattice

Each vertex has two spatial links and one temporal link. The pin uses
only the spatial ones. The chart integral can depend on all three.
-/

noncomputable section
open MeasureTheory Filter Real
open scoped Quaternion
namespace KSVacuum.Physical
open Haar Weak Oscillator

variable {N L M m n : ℕ} {x c α δ t U Y : ℝ} {hm : 1 < m} {q : Threshold}
  {p : Constants m q c} {g : Split m hm N x}

abbrev Bond (L n : ℕ) := Fin n × Sites L × Option Axis

abbrev Terminal (L n : ℕ) := Bond L n → GroupQ

namespace Terminal

theorem count (L n : ℕ) : Fintype.card (Bond L n) = 3*(L^2*n) := by
  simp only [Bond,Sites,Fintype.card_prod,Fintype.card_fin,Fintype.card_option,
    show Fintype.card Axis = 2 by decide]
  ring

variable (hl : 0 < L) (r : Plan L M) (z : Terminal L n)

def spatial (hl : 0 < L) (z : Terminal L n) (j : Fin n) : Links :=
  field hl (fun v => z (j,v.1,some v.2))

theorem unit (j : Fin n) : Unitary (spatial hl z j) := unitary _ _

theorem randomLinks (j : Fin n) : RandomLinks fun z : Terminal L n => spatial hl z j :=
  fun v i => measurable_repr.comp (measurable_pi_apply (j,lattice hl v,some i))

theorem regular {z : Terminal L n} (hz : z ∈ box _ x) (j : Fin n) (v : Site) (i : Axis) :
    ‖spatial hl z j v i - 1‖ ≤ x^2 :=
  le_of_lt (hz (j,lattice hl v,some i) (Set.mem_univ _))

def cost (hl : 0 < L) (r : Plan L M) (δ x α : ℝ) (z : Terminal L n) :=
  α*δ/x * ∑ j, r.pin Smoothing.profile (spatial hl z j)

def tilt (hl : 0 < L) (r : Plan L M) (δ x α : ℝ) (z : Terminal L n) :=
  exp (-cost hl r δ x α z)

theorem tilt_range (hx : 0 < x) (hd : 0 < δ) (ha : 0 ≤ α) :
    tilt hl r δ x α z ∈ Set.Icc (0:ℝ) 1 :=
  ⟨(exp_pos _).le, exp_le_one_iff.mpr (neg_nonpos.mpr
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ =>
      (r.pin_bounds _ (unit hl z j).ball).1)))⟩

theorem tilt_measurable (δ x α : ℝ) :
    Measurable (fun z : Terminal L n => tilt hl r δ x α z) := by
  have red {k : ℕ} (s : Plan k M) {f : Terminal L n → Links} (hf : RandomLinks f) :
      RandomLinks fun y => s.reduce Smoothing.profile (f y) := by
    induction s generalizing f with
    | done => exact hf
    | step b s ih => exact ih r (hf.block b)
  let : MeasurableSpace ℍ := borel _
  let : BorelSpace ℍ := ⟨rfl⟩
  unfold tilt cost
  apply Measurable.exp
  apply Measurable.neg
  apply Measurable.const_mul
  refine Finset.measurable_fun_sum (f := fun j (z : Terminal L n) =>
    r.pin Smoothing.profile (spatial hl z j)) Finset.univ ?_
  intro j _
  have a (i : Axis) := (((red r (randomLinks (n := n) hl j)).path 0 i M).sub_const 1).norm.pow_const 2
  exact ((a .x).add (a .y)).const_mul 2

theorem tilt_small (hr : r.Large) (hx : 0 < x) (hd : 0 < δ)
    (ha : α ≤ 1) (ht : (n:ℝ)*δ*(4*(L:ℝ)^4*x^3) ≤ 1)
    {z : Terminal L n} (hz : z ∈ box _ x) : exp (-1) ≤ tilt hl r δ x α z := by
  apply exp_le_exp.mpr
  apply neg_le_neg
  apply le_trans (ball_weight hr hl hx hd ha (fun j => (unit hl z j).ball) (regular hl hz))
  rwa [Fintype.card_fin]

end Terminal
end KSVacuum.Physical
