import KSVacuum.CoarseFrameBandDecode

/-!
# The analytic matching chart from three physical parent laws
-/

noncomputable section
open Finset
open scoped Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh.Band

open Atlas
variable {k n m l r R N M T : ℕ}
  [NeZero N] [NeZero M] [NeZero T] [NeZero n] [NeZero m] [NeZero l]
  (P : Mesh k N M T n m l) (w : Window k)
open Neumann MeasureTheory Real

variable {d h : ℕ} {B L U : Edge n m l → GroupQ}
  {α c m₀ C R₀ V b A z cost : ℝ}
  {D : Box P.Scalar} {F Q W : Potential P.Scalar}
  {S₀ S₁ S₂ : Set (P.Scalar → ℝ)} {x : P.Scalar → ℝ}
  {τ σ₁ σ₂ : Measure (Edge N M T → GroupQ)}

/-- Each of the three distinct parent laws is reconstructed with the
normalized product of all internal Haar gauges. The target needs to agree
with the left source on one band and with the right source on the other. -/
def chart (Y : Bands.Stage (Edge N M T → GroupQ) (Index N M r → GroupQ))
    (hl : Y.left = observe N M T r false) (hr : Y.right = observe N M T r true)
    (s : ∀ τ, P.time.axis.t τ = τ*k) (sz : T = l*k) (g : Room k T l r R d)
    (a : Curvature B w.parent)
    (e₁ : B ∘ read n m l R false = L ∘ read n m l R false)
    (e₂ : B ∘ read n m l R true = U ∘ read n m l R true)
    (cmp : Comparison (rightPins P r) (leftPins P r) D F Q W P.scalarGrid
      α c m₀ C R₀ V h (A*log (1/z)) z)
    (cut : Neumann.Ready α c m₀ C V h b A z) (pos : 0 < b)
    (bill : charge α c m₀ C R₀ V h * (Fintype.card P.Scalar : ℝ) *
      (z^4 + Scales.tail (c*(thin α c m₀ V h b)^2/8) z) ≤ cost)
    (m₁ : MeasurableSet S₁) (m₂ : MeasurableSet S₂) (m₀' : MeasurableSet S₀)
    (cen : Center D F x)
    (l₁ : Source D Q S₁ (fun j : Pins (leftPins P r) => j.val.val)
      (Cube.width (thin α c m₀ V h b) z))
    (l₂ : Source D W S₂ (fun j : Pins (rightPins P r) => j.val)
      (Cube.width (thin α c m₀ V h b) z))
    (margin : ∀ j, D.lo j + Cube.width b z ≤ x j ∧ x j + Cube.width b z ≤ D.hi j)
    (reg : Neumann.window x (Cube.width b z) Set.univ ⊆ S₀)
    (t₁ : MeasurePreserving (localField P w L)
      (((D.law (z⁻¹ • Q.U)).restrict S₁).prod (product probability P.Internal)) σ₁)
    (t₂ : MeasurePreserving (localField P w U)
      (((D.law (z⁻¹ • W.U)).restrict S₂).prod (product probability P.Internal)) σ₂)
    (t₀ : MeasurePreserving (localField P w B)
      (((D.law (z⁻¹ • F.U)).restrict S₀).prod (product probability P.Internal)) τ) :
    Neumann.Chart Y τ σ₁ σ₂ cost where
  I := P.Scalar
  p := rightPins P r
  q := leftPins P r
  B := D
  P := F
  Q := Q
  W := W
  G := P.scalarGrid
  α := α
  c := c
  M := m₀
  C := C
  R := R₀
  V := V
  k := h
  b := b
  A := A
  r := z
  compares := cmp
  cutoff := cut
  positive := pos
  cost := bill
  S := S₁
  U := S₂
  T := S₀
  mS := m₁
  mU := m₂
  mT := m₀'
  m := x
  center := cen
  strict₁ := l₁
  strict₂ := l₂
  margin := margin
  regular := reg
  Z := LeftGauge P r
  Λ := RightGauge P r
  ρ := leftLaw P r
  θ := rightLaw P r
  f := leftFunction P w r B
  g := rightFunction P w r B
  mf := left_meas P w r a
  mg := right_meas P w r a
  source₁ := by rw [hl]; exact decode_left P w s sz g t₁ e₁.symm
  source₂ := by rw [hr]; exact decode_right P w s sz g t₂ e₂.symm
  target := by
    have f : Y.band = fun X => (observe N M T r false X,observe N M T r true X) := by
      funext X
      rw [Bands.Stage.band,hl,hr]
    rw [f]
    exact decode_pair P w s sz g t₀

end KSVacuum.Haar.Forest.Rect.Mesh.Band
