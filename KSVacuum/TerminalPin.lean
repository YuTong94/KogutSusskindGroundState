import KSVacuum.WeakSchedule

/-!
# Localization of both pins at retained spatial slices, §6.1

One and the same factorization works for all configurations, for
the linear response and for every choice of smoothing above the cut.
-/

noncomputable section
namespace KSVacuum
namespace Weak

variable {N M L D : ℕ} {r : Plan N M} {x : ℝ}

def Tested (r : Plan N M) (L : ℕ) (x : ℝ) (U : Links) :=
  ∀ k ∈ r.inputs, L < k → Curvature (r.atSize U k) ((x/k)^η)

structure Factors (r : Plan N M) (f : Plan N L) (t : Plan L M) (x : ℝ) (D : ℕ) : Prop where
  large : t.Large
  pitches : t.Pitches D
  field : ∀ U : Links, r.atSize U L = f.reduce Profile.exactRule U
  output : ∀ (p : Profile) (U : Links), r.reduce p U = t.reduce p (f.reduce p U)
  linear : ∀ {E : Type} [AddCommGroup E] [Module ℝ E] (A : Cochain E),
    Linear.B r A = Linear.B t (Linear.reduce f A)
  agree : ∀ (p : Profile) (U : Links), Unitary U → Tested r L x U →
    f.reduce p U = f.reduce Profile.exactRule U

theorem factor_exists (hr : r.Large) (hm : 0 < M) (hp : r.Pitches D) (hx : 0 < x)
    (hc : x ^ η ≤ cap D) (hL : L ∈ r.inputs) :
    ∃ (f : Plan N L) (t : Plan L M), Factors r f t x D := by
  induction r with
  | done => simp [Plan.inputs] at hL
  | @step N K M s u ih =>
    rw [Plan.inputs,Finset.mem_insert] at hL
    by_cases e : L = N
    · subst L
      exact ⟨.done,.step s u,hr,hp,fun U => by simp [Plan.atSize,Plan.reduce],
        fun _ _ => rfl, fun _ => rfl,fun _ _ _ _ => rfl⟩
    have h₁ := regular_threshold hr hm hx hc
    rw [Plan.Large] at hr
    rw [Plan.Pitches] at hp
    have h₂ : K < N := (lt_mul_of_one_lt_left s.pos (by omega : 1 < s.pitch)).trans_le
      (Nat.div_mul_le_self N K)
    obtain ⟨f,t,g⟩ := ih hr.2 hm hp.2 (hL.resolve_left e)
    refine ⟨.step s f,t,g.large,g.pitches,?_,?_,?_,?_⟩
    · intro U
      rw [Plan.atSize,ite_eq_right e,Plan.reduce,g.field]
    · intro p U
      exact g.output p (s.block p U)
    · intro E _ _ A
      exact g.linear (Linear.block s A)
    · intro p U hu ht
      have h₃ := ((Plan.inputs_le (hL.resolve_left e)).trans_lt h₂)
      have h₄ := ht N (Finset.mem_insert_self _ _) h₃
      rw [Plan.atSize,ite_eq_left rfl] at h₄
      have h₅ : Curvature U (radius D u.depth) := fun v => (h₄ v).trans h₁
      rw [Plan.reduce,Plan.reduce,s.block_agrees hu h₅ (regular hp.1 u.depth) p]
      apply g.agree _ _ (s.block_exact_unitary hu)
      intro k hk h
      have a := ht _ (Finset.mem_insert_of_mem hk) h
      rwa [Plan.atSize,ite_eq_right ((Plan.inputs_le hk).trans_lt h₂).ne] at a

namespace Factors
variable {t : Plan L M} {f : Plan N L} (g : Factors r f t x D)
include g

theorem period (p : Profile) {U : Links} (hu : Unitary U) (h : Tested r L x U) (i : Axis) :
    r.period p U i = t.period p (r.atSize U L) i := by
  rw [Plan.period,Plan.period,g.output,g.agree p U hu h,g.field]

theorem pin (p : Profile) {U : Links} (hu : Unitary U) (h : Tested r L x U) :
    r.pin p U = t.pin p (r.atSize U L) := by
  simp only [Plan.pin,g.period p hu h]

theorem agreement {U : Links} (hu : Unitary U) (h : Tested r L x U) (hm : 0 < M)
    (ha : Curvature (r.atSize U L) (x^η)) (hb : (L:ℝ)^4 * x^η ≤ cap D) :
    r.reduce Smoothing.profile U = r.reduce Profile.exactRule U := by
  have he := r.atSize_unitary hu L
  have hist := continuation he g.large hm g.pitches ha hb
  rw [g.output,g.output Profile.exactRule,g.agree _ _ hu h,← g.field]
  exact hist.agreement he

end Factors
end Weak
end KSVacuum
