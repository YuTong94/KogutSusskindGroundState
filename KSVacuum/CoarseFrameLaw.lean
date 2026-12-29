import KSVacuum.CoarseFrameCompletion

/-!
# Filling the coarse rectangular stage on the original Haar product
-/

noncomputable section
open Finset
open scoped Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.CoarseFrame

open MeasureTheory Bands Bands.Geometry
variable {κ : Type} [Fintype κ] {N M T : ℕ} [NeZero N] [NeZero M] [NeZero T]
  {p q : κ → Edge N M T} {ε δ r t B : ℝ}

abbrev State (N M T : ℕ) := Edge N M T → GroupQ

def bandLaw (N M T : ℕ) [NeZero N] [NeZero M] [NeZero T] (s : ℝ) :=
  (product probability (Edge N M T)).restrict {U | Mesh.Round U s}

def chordLaw (N M T : ℕ) [NeZero N] [NeZero M] [NeZero T] (s : ℝ) :=
  (product probability (Edge N M T)).restrict {U | (board N M T).regular U s}

theorem bandLaw_eq (N M T : ℕ) [NeZero N] [NeZero M] [NeZero T]
    (b : 0 ≤ δ) (d : δ ≤ 2*Real.pi) :
    bandLaw N M T δ = chordLaw N M T (Mesh.chord δ) := by
  rw [bandLaw,chordLaw]
  exact congrArg _ (Set.ext fun _ => (regular_round b d).symm)

variable (h : Function.Injective (Sum.elim p q))
  (Y : Stage (State N M T) (κ → GroupQ))
  (l : ∀ U, Y.left U = U ∘ p) (j : ∀ U, Y.right U = U ∘ q)
include l j in
theorem decode_projection (s : ℝ) :
    MeasurePreserving Prod.fst
      ((chartLaw κ (Unused p q)).restrict
        (decode h ⁻¹' {U | (board N M T).regular U s}))
      ((chordLaw N M T s).map Y.band) := by
  refine Bands.projection (Y := Y) (Ω := Unused p q → GroupQ)
    (m := (product probability κ).prod (product probability κ))
    (ρ := product probability (Unused p q)) (f := decode h)
    (τ := product probability (Edge N M T)) (G := {U | (board N M T).regular U s})
    (decode_law h) ((board N M T).test s) ?_
  intro z
  rw [Stage.band,l,j]
  exact Prod.ext (funext (decode_left h z)) (funext (decode_right h z))

def chord_filling
    (src : Y.source = chordLaw N M T δ) (dst : Y.target = chordLaw N M T t)
    (sep : (board N M T).Separated (Set.range p) (Set.range q) r)
    (small : ∀ U, (board N M T).regular U δ → (board N M T).inFrame U r)
    (k : 0 < ε) (u : ε ≤ 1) (bill : boxLoss ε (Fintype.card (Unused p q)) ≤ B)
    (budget : δ + 72*r^2 + 4*ε^2 ≤ t)
    (h : Function.Injective (Sum.elim p q))
    (l : ∀ U, Y.left U = U ∘ p) (j : ∀ U, Y.right U = U ∘ q) : Filling Y B where
  ι := Unused p q
  m := product probability κ
  r := ε
  pos := k
  small := u
  cost := bill
  A := decode h ⁻¹' {U | (board N M T).regular U t}
  H := decode h ⁻¹' {U | (board N M T).regular U δ}
  ordinary := (decode_law h).measurable ((board N M T).test t)
  strict := (decode_law h).measurable ((board N M T).test δ)
  src := by rw [src]; exact decode_projection h Y l j _
  dst := by rw [dst]; exact decode_projection h Y l j _
  centers := fun i y a b => centers h sep small k budget i y a b

end KSVacuum.Haar.Forest.Rect.CoarseFrame
