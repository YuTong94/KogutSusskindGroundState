import KSVacuum.ChartOffset

/-!
# The chart input at fixed twist suffices for the averaged thermal comparison
-/

noncomputable section
open MeasureTheory Real
open scoped Quaternion
namespace KSVacuum.Weak
open Haar Oscillator
open CircleLog (Rotation stack)

variable {N m L M n k : ℕ} {hm : 1 < m} {hn : 0 < N} {hl : 0 < L}
  {δ x A B C α a b r D z₀ I Y : ℝ} {p : ChartScale m} {q : Threshold}
  {R₀ : Plan L M}
variable {u : Conversion a B b D A x} {c : ℝ}

structure FiberChart (u : Conversion a B b D A x) (hn : 0 < N) (hm : 1 < m)
    (hl : 0 < L) (k n : ℕ) (R₀ : Plan L M) (p : ChartScale m)
    (r α c I : ℝ) where
  τ : Fin n → Fin n
  w : GroupQ → Fin n → ℍ
  unit : ∀ g j, ‖w g j‖ = 1
  O : GroupQ → Fin n → ℍ →ₗᵢ[ℝ] ℍ
  S : GroupQ → Coordinates.Space hl (Fin n) → ℝ
  F : GroupQ → Coordinates.Space hl (Fin n) → ℝ
  measurable : ∀ g, Measurable (S g)
  maxwell : ∀ g, Maxwell hl τ (O g) x p.C (F g)
  words : ∀ g z, z ∈ domain hl R₀ τ (w g) r x → HalfWords p r x (S g z) (F g z)
  physical : I = exp (k * u.physical) * average (fun g => restricted (domain hl R₀ τ (w g) r x)
    (chartAction hl R₀ α (c*r/x) x (S g)))
  closure : AEStronglyMeasurable (fun g =>
    ∫ z, density (freeAction hl R₀ α (c*r/x) x (F g)) z) probability
  twist : GroupQ → ℕ → Rotation (Fin 3)
  quadratic : ∀ g, amplitude hn hm n (c*r/x) α g =
    exp (k*u.microscopic) * u.factor k (twist g) *
      ∫ z, density (freeAction hl R₀ α (c*r/x) x (F g)) z

theorem FiberChart.thermal (v : FiberChart u hn hm hl k n R₀ p r α c I)
    (hc : u.Controlled z₀) (hw : defect a B b D A x ≤ p.remainder x/2)
    {l : ℕ} (ht : 0 < l) (hk : 0 < k) (hk' : k ≤ 2) (he : n = k*l)
    (hd : 0 < c*r/x) (hf : Mesh.Fine m (c*r/x))
    (ha : 1/2 ≤ α) (hu : α ≤ 1) :
    Nonempty (ThermalChart hl n R₀ p x r α c I
      (n*(c*r/x)*u.shift l (c*r/x) z₀ + gaussianLog hn hm n (c*r/x) α)) := by
  subst n
  obtain ⟨w,e,g⟩ := u.offset hc hk hk' ht hd hf ha hu _ v.closure
    (fun _ => integral_nonneg fun _ => (exp_pos _).le) v.twist v.quadratic
  refine ⟨⟨v.τ,v.w,v.unit,v.O,fun a z => v.S a z + w,v.F,
    fun j => (v.measurable j).add measurable_const,v.maxwell,
    fun j z h => (v.words j z h).shift (e.trans hw),k*u.physical+w,?_,g⟩⟩
  rw [constant_shift]
  exact v.physical

end KSVacuum.Weak
