import KSVacuum.CoarseFrameBandFiber

/-!
# The three reconstruction certificates for a matching parent triple
-/

noncomputable section
open Finset
open scoped Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh.Band

open Atlas
variable {k n m l r R N M T : ℕ}
  [NeZero N] [NeZero M] [NeZero T] [NeZero n] [NeZero m] [NeZero l]
  (P : Mesh k N M T n m l) (w : Window k)
open Neumann MeasureTheory

abbrev leftLaw (r : ℕ) := product probability (Pins (leftAux P r))
abbrev rightLaw (r : ℕ) := product probability (Pins (rightAux P r))

def observe (N M T r : ℕ) (a : Bool) (U : Edge N M T → GroupQ) :=
  U ∘ read N M T r a

variable {d : ℕ} {B C : Edge n m l → GroupQ}
  (s : ∀ τ, P.time.axis.t τ = τ*k) (sz : T = l*k) (g : Room k T l r R d)
  {μ : Measure (P.Scalar → ℝ)} {ν : Measure (Edge N M T → GroupQ)}
  (e : MeasurePreserving (localField P w B) (μ.prod (product probability P.Internal)) ν)

/-- The auxiliary probability space contains every internal gauge, even when
only a proper subset of the gauges is needed to reconstruct a readout. -/
def decode_left (u : B ∘ read n m l R false = C ∘ read n m l R false) :
    Decode μ ν (leftLaw P r) (Neumann.left (rightPins P r) (leftPins P r))
      (observe N M T r false) (leftFunction P w r C) where
  Ω := P.Internal → GroupQ
  law := product probability P.Internal
  visible z i := z.2 i.val.val
  meas := (gauges_left (rightAux P r) (leftAux P r)).measurable.comp measurable_snd
  constant := Filter.Eventually.of_forall fun _ => gauges_left (rightAux P r) (leftAux P r)
  field := localField P w B
  reconstruct := e
  local_read := Filter.Eventually.of_forall (fiber_left P w s sz g u)

def decode_right (u : B ∘ read n m l R true = C ∘ read n m l R true) :
    Decode μ ν (rightLaw P r) (Neumann.project (rightPins P r))
      (observe N M T r true) (rightFunction P w r C) where
  Ω := P.Internal → GroupQ
  law := product probability P.Internal
  visible z i := z.2 i.val
  meas := (gauges_right (rightAux P r)).measurable.comp measurable_snd
  constant := Filter.Eventually.of_forall fun _ => gauges_right (rightAux P r)
  field := localField P w B
  reconstruct := e
  local_read := Filter.Eventually.of_forall (fiber_right P w s sz g u)

def decode_pair :
    Decode μ ν ((leftLaw P r).prod (rightLaw P r))
      (Neumann.pair (rightPins P r) (leftPins P r))
      (fun U => (observe N M T r false U,observe N M T r true U))
      (readPair (leftFunction P w r B) (rightFunction P w r B)) where
  Ω := P.Internal → GroupQ
  law := product probability P.Internal
  visible z := gauges (rightAux P r) (leftAux P r) z.2
  meas := (gauges_law (rightAux P r) (leftAux P r)).measurable.comp measurable_snd
  constant := Filter.Eventually.of_forall fun _ => gauges_law (rightAux P r) (leftAux P r)
  field := localField P w B
  reconstruct := e
  local_read := Filter.Eventually.of_forall fun z =>
    Prod.ext (fiber_left P w s sz g (B := B) rfl z) (fiber_right P w s sz g (B := B) rfl z)

end KSVacuum.Haar.Forest.Rect.Mesh.Band
