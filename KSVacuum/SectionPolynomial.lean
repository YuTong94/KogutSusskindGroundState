import KSVacuum.LocalizationBill
import KSVacuum.GaugeContinuity

/-!
# Pointwise polynomial representatives on the tree section
-/

noncomputable section
open Finset Real
open scoped Quaternion InnerProductSpace
namespace KSVacuum.Physical.Slice
open Haar Hodge Initialization Oscillator.Colour

variable {N m : ℕ} (hn : 0 < N) (g : Gauge N)

open Atlas MeasureTheory Set Metric Filter Topology
variable {d K C s t x : ℝ} {z : Residual N}

open Well
variable {hn : 0 < N} {hm : 1 < m}

variable (a : Room hn hm d K C s)
local notation "δ" => Well.delta C N s
local notation "χ" => Atlas.interior hn s
local notation "L₀" => Well.line hn hm

variable {f : Residual N → ℂ} (b : Local hn s f) {U : Config N}
local notation "W₀" => weight (N := N) d


local notation "E₀" => Oscillator.vacuumEnergy hn (Sigma.snd (Plan.manuscript m hm N)) 1
local notation "μ₀" => Initialization.normal (covariance hn hm (s^4))
local notation "γ" => covariance_range hn hm a.width_pos
local notation "M₀" => height m N

open Test
variable {p : Functions N} (hp : ∀ i, Reg hn i p)
local notation "η" => a.extend (bell_local hn a.pos)


def restriction (p : Functions N) (z : Residual N) := p (sectionCfg z)

theorem restrict_word (w : Word N) : ContDiff ℝ 1 (restriction (word w)) := by
  induction w with
  | nil => exact contDiff_const (c := (1:ℂ))
  | cons e w ih =>
    have h : ContDiff ℝ 1 (restriction (atom e)) :=
      Complex.ofRealCLM.contDiff.comp
        ((contDiff_const (c := e.2)).inner ℝ (section_smooth e.1))
    exact h.mul ih

theorem polynomial {n : ℕ} (h : p ∈ Test.cut N n) :
    (∀ i, Reg hn i p) ∧ ContDiff ℝ 1 (restriction p) := by
  induction h using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨w,_,rfl⟩ := hy
    exact ⟨(word_smooth hn w).first, restrict_word _⟩
  | zero =>
    exact ⟨fun i => by simp [Reg],contDiff_const (c := (0:ℂ))⟩
  | add a b _ _ ha hb =>
    exact ⟨fun i => (ha.1 i).add (hb.1 i),ha.2.add hb.2⟩
  | smul c f _ hf =>
    refine ⟨fun i => ?_, (contDiff_const (c := c)).smul hf.2⟩
    change DifferentiableAt ℝ (fun t => c • translate hn i f t) 0
    exact (hf.1 i).const_smul c

structure Representative (v : States hn .physical) (p : Functions N) : Prop where
  eq : v.val = wave N p
  regular : ∀ i, Reg hn i p
  smooth : ContDiff ℝ 1 (restriction p)

variable {v : States hn .physical}

theorem represent {n : ℕ} (h : v.val ∈ Poly.space N n) :
    ∃ p, Representative v p := by
  obtain ⟨p,e,k⟩ := h
  exact ⟨p,k.symm,(polynomial (hn := hn) e).1,(polynomial (hn := hn) e).2⟩

theorem Representative.gauge (h : Representative v p) (g : Gauge N) (U : Config N) :
    p (transform hn g U) = p U := by
  let q : Functions N := p.comp ⟨_,(continuous_transform hn).comp
    (show Continuous (fun U : Config N => (g,U)) by fun_prop)⟩
  have e : wave N q = pull hn g (wave N p) := by
    apply Lp.ext
    exact (wave_value q).trans ((pull_ae hn g _).trans
      ((transform_preserves hn g).quasiMeasurePreserving.ae_eq_comp (wave_value p))).symm
  rw [← h.eq,fixed,h.eq] at e
  exact DFunLike.congr_fun (wave_injective N e) U

theorem Representative.chart (h : Representative v p) (hu : U ∈ region hn d) :
    restriction p (Slice.coord hn U) = p U := by
  rw [restriction,← transform_section hn (coord_recover hu).symm,h.gauge]

end KSVacuum.Physical.Slice
