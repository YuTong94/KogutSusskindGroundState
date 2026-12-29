import KSVacuum.MicroBarrierLinks

/-!
# Supporting tests with nonsmooth factors independent of the active edge
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

variable {f g : GroupQ → ℝ} {i : Fin 3}

theorem HasAngular.scale (h : HasAngular i f g) (c : ℝ) :
    HasAngular i (fun p => f p * c) (fun p => g p * c) :=
  ⟨h.continuous.mul continuous_const,h.regular.mul continuous_const,
    fun q t => (h.along q t).mul_const c⟩

theorem angular_scale (i : Fin 3) (f : GroupQ → ℝ) (c : ℝ) :
    angularD i (fun p => f p * c) = fun p => angularD i f p * c := by
  funext p
  exact deriv_mul_const_field _

theorem LinkSmooth.scale (h : LinkSmooth f) (c : ℝ) :
    LinkSmooth (fun p => f p * c) := by
  constructor
  · intro i
    rw [angular_scale]
    exact (h.first i).scale c
  intro i
  rw [angular_scale,angular_scale]
  exact (h.second i).scale c

theorem lapOne_scale (f : GroupQ → ℝ) (c : ℝ) (q : GroupQ) :
    lapOne (fun p => f p * c) q = lapOne f q * c := by
  simp only [lapOne,angular_scale,sum_mul]

namespace Barrier
variable {I : Type} {e : I} {M : LinkField I → ℝ}

def Ignores (e : I) (M : LinkField I → ℝ) := ∀ Y q, M (plug e Y q) = M Y

theorem Ignores.restrict (h : Ignores e M) (F : LinkField I → ℝ) (X : LinkField I) :
    (fun Y => F Y * M Y) ∘ plug e X = fun q => (F ∘ plug e X) q * M X := by
  funext q
  simp only [Function.comp_apply,h X q]

theorem Ignores.lap (h : Ignores e M) (F : LinkField I → ℝ) (Y : LinkField I) :
    lapAt e (fun X => F X * M X) Y = lapAt e F Y * M Y := by
  rw [lapAt,h.restrict,lapOne_scale]
  rfl

variable [Fintype I] {U F : Profile I} {l c : ℝ} {D : Set (LinkField I)}

theorem Smooth.support (h : Smooth l c Set.univ U) (u : Continuous M)
    (v : Ignores e M) (r : Joint l c F)
    (p : ∀ s ∈ Set.Icc l c, ∀ Y, U s Y * M Y ≤ F s Y)
    (q : ∀ s ∈ Set.Icc l c, ∀ X ∈ D, ∀ Y, Y e = X e → U s Y * M Y = F s Y) :
    Supports D e (restrictTime l c F) (restrictTime l c (fun s Y => U s Y * M Y)) := by
  refine ⟨fun s => r.at_time s.property,fun s => p s s.property,fun s => q s s.property,?_,?_⟩
  · intro s X
    rw [restrictTime,v.restrict]
    exact (h.link s.property e X).scale (M X)
  have d : Continuous (fun x : Set.Icc l c × LinkField I => lapAt e (U x.1) x.2) := h.lap e
  change Continuous (fun x : Set.Icc l c × LinkField I =>
    lapAt e (fun Y => U x.1 Y * M Y) x.2)
  simp only [v.lap]
  exact d.mul (u.comp continuous_snd)

theorem Smooth.self_support (h : Smooth l c Set.univ U) (D : Set (LinkField I)) (e : I) :
    Supports D e (restrictTime l c U) (restrictTime l c U) :=
  ⟨fun s => h.joint.at_time s.property,fun _ _ => le_rfl,fun _ _ _ _ _ => rfl,
    fun s X => h.link s.property e X,h.lap e⟩

end Barrier

end KSVacuum.Physical.PW.Micro
