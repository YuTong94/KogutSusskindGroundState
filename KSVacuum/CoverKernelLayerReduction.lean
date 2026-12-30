import KSVacuum.CoverKernelLayerInitial
import KSVacuum.PhysicalGaussianPath

/-!
# Reduction to single-step Gaussian changes of variables with specified endpoints
-/

noncomputable section
open Finset Real MeasureTheory
open scoped Classical Quaternion
namespace KSVacuum.Haar.Forest.Rect.Slices.ScheduledRun

open Physical Mesh RunPlan TreeChart
open Uneven.Slab.Elliptic Uneven.Slab

open Weak.Gaussian
variable {N l l₀ k m n j : ℕ} {hm : 1 < m} {x c ρ α B δ D : ℝ}
  {g : Weak.Split m hm N x} (a : ScheduledRun g l n j) [NeZero N]
  (v : Mesh.MicroSlice.Parameters m c)

/-- The first and last integrals are fixed. Each step consists of the
Jacobian and the completed square on the free coordinates of that step. -/
def reductions (p : ℕ → CircleLog.Layer α B δ D) (k : ℕ) (σ : ℝ) : Prop :=
  ∀ Ω, ∃ (X : ℕ → Type) (μ : ∀ i, MeasureSpace (X i)),
    let _ := μ
    (∀ i, SFinite (volume : Measure (X i))) ∧
    ∃ (E : ∀ i, X i → ℝ) (O : ℕ → CircleLog.Rotation (Fin 3)),
      mass (a.fineAction v σ Ω) = mass (E (j+1)) ∧
      mass (E 0) = mass (a.free v σ Ω) ∧
      ∀ i < j+1, Nonempty (Reduction (p i) k (O i) (E (i+1)) (E i))

theorem amplitude_of_reductions (hx : 0 < x) (q : MicroEuler.Short ρ) (d : c < ρ)
    (σ : ℝ) (e : l = k*l₀) {p : ℕ → CircleLog.Layer α B δ D}
    (h : a.reductions v p k σ) :
    a.amplitudeLaw v p (logInitial N l₀ m n j hm x c) k σ := by
  intro Ω
  obtain ⟨X,μ,t,E,O,f,g,u⟩ := h Ω
  refine ⟨O,?_⟩
  rw [a.initial_amplitude v hx q d σ e Ω,f,descend p O E u,g,mul_assoc]

variable {v a}

/-- The only unknown scalar in the abstract Gaussian pair is now
computed from the actual free transfer and the based gauge integral. -/
theorem gaussian_of_reductions (a : ScheduledRun g l n j) (b : ScheduledRun g (2*l) n j)
    (hx : 0 < x) (q : MicroEuler.Short ρ) (d : c < ρ)
    (p : a.plan.Blocks α B δ D)
    (f : a.reductions v (p.layers (div_pos hx (Nat.cast_pos.mpr (NeZero.pos N)))) 1 1)
    (h : b.reductions v (p.layers (div_pos hx (Nat.cast_pos.mpr (NeZero.pos N)))) 2 1)
    (u : b.reductions v (p.layers (div_pos hx (Nat.cast_pos.mpr (NeZero.pos N)))) 2 (1/2)) :
    Nonempty (GaussianPair a b v hx α B δ D) :=
  ⟨⟨p,logInitial N l m n j hm x c,
    a.amplitude_of_reductions v hx q d _ (one_mul l).symm f,
    b.amplitude_of_reductions v hx q d _ rfl h,
    b.amplitude_of_reductions v hx q d _ rfl u⟩⟩

end KSVacuum.Haar.Forest.Rect.Slices.ScheduledRun
