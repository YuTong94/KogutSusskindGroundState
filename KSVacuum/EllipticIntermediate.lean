import KSVacuum.EllipticHalfOpen

/-!
# Draft (29) for regular finite tori, uniformly over periods and unequal words
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open scoped InnerProductSpace ComplexConjugate
open LinearMap
variable {k m N : ℕ} [NeZero m] [NeZero N] {g f : AxisMap k}
variable {D : ℂ} {B c t α H : ℝ} (h : g.Regular m N) (p' : f.Regular m N)
  (a : Parameters D c t B)
variable {T : ℕ} {i j : Link m}
variable {β : ℝ} {z : Site N}
variable (hc : 0 < c) (e : scale c ≤ B)
variable (i : Link m)

def Intermediate (h : g.Regular m N) (p' : f.Regular m N) (hc : 0 < c) (e : scale c ≤ B)
    (γ C : ℝ) :=
  ∀ (r l P T : ℕ) [NeZero l] [NeZero T], 0 < P → k = r*P →
    ∀ (D : Readback r N l) (j : Site l),
    let x := cellRoot g f m (D.root j)
    (∀ t ∈ Set.Icc (0:ℝ) 1,
      ∑ d : Fin T, ∑ i, exp (γ * travel i x d) * ‖spaceEntry h p' hc e D j t d i‖ ≤
        C * (P:ℝ)⁻¹^2 * (1+log P)) ∧
    ∀ (a : Fin 3), a ≠ 2 → ∀ t : ℝ, 0 ≤ t → t+(P:ℝ)⁻¹ ≤ 1 →
      ∑ d : Fin T, ∑ i, exp (γ * travel i x d) * ‖timeEntry h p' hc e D j (P:ℝ)⁻¹ t a d i‖ ≤
        C * (P:ℝ)⁻¹^2

theorem Level.of_ratio {r P : ℕ} (hk : 0 < k) (p : 0 < P) (u : k = r*P) :
    Level k r (P:ℝ)⁻¹ := by
  subst k
  refine ⟨Nat.pos_of_mul_pos_right hk,Nat.le_mul_of_pos_right _ p,?_⟩
  rw [Nat.cast_mul,mul_assoc,mul_inv_cancel₀ (by positivity),mul_one]

theorem intermediate (w : Rate B α) (u : α ≤ jointExponent B)
    (v : ColumnMass g m N) (b : ColumnMass f m N) :
    Intermediate h p' hc e (α/2) (faceCost B α) := by
  intro r l P T _ _ p t D j
  have s := Level.of_ratio (lt_of_lt_of_le (by norm_num) g.large) p t
  have a := cell_near h.toRepeats p'.toRepeats (D.root j)
  constructor
  · intro t ht
    simpa only [loss,inv_inv] using
      space_rows (T := T) h p' hc e D w u v b s a ht
  intro q hq t ht he
  exact time_rows h p' hc e D w u v b s a hq ht he

theorem intermediate_patterns {c₀ c₁ : ℝ} (h₀ : 0 < c₀) (h₁ : c₀ ≤ c₁) :
    ∃ γ C : ℝ, 0 < γ ∧ 0 ≤ C ∧
    ∀ {m N b n : ℕ} [NeZero m] [NeZero N] (s r : Pattern n) (hb : 0 < b)
      (hs : ∀ i : ℤ, s.p (i+b*m) = s.p i + N) (hr : ∀ i : ℤ, r.p (i+b*m) = r.p i + N)
      {c : ℝ} (q : c ∈ Set.Icc c₀ c₁),
      Intermediate (s.regular hb hs) (r.regular hb hr) (h₀.trans_le q.1)
        (compact_parameters h₀ q 0).aspect γ C := by
  have p := h₀.trans_le h₁
  obtain ⟨α,w,u⟩ := boundary_rate (show 0 < 3/c₀+c₁ by positivity)
  refine ⟨α/2,_,half_pos w.pos,faceCost_nonneg w,?_⟩
  intro m N b n _ _ s r hb hs hr c q
  exact intermediate _ _ _ _ w u (pattern_mass s hb hs) (pattern_mass r hb hr)

theorem intermediate_manuscript {c₀ c₁ : ℝ} (h₀ : 0 < c₀) (h₁ : c₀ ≤ c₁) :
    ∃ γ C : ℝ, 0 < γ ∧ 0 ≤ C ∧
    ∀ {m N b : ℕ} [NeZero m] [NeZero N] (s : Grid N (b*m)) (hb : 0 < b)
      (hn : 100 ≤ s.pitch) {c : ℝ} (q : c ∈ Set.Icc c₀ c₁),
      let f := (Pattern.actual s hn).axis hb
      ∃ h : f.Regular m N,
        Intermediate h h (h₀.trans_le q.1) (compact_parameters h₀ q 0).aspect γ C := by
  obtain ⟨γ,C,p,u,v⟩ := intermediate_patterns h₀ h₁
  refine ⟨γ,C,p,u,?_⟩
  intro m N b _ _ s hb hn c q
  have hs : ∀ i : ℤ, (Pattern.actual s hn).p (i+b*m) = (Pattern.actual s hn).p i + N :=
    fun i => by simpa only [Pattern.actual,Nat.cast_mul] using s.knot_period i
  exact ⟨_,v _ _ hb hs hs q⟩

end KSVacuum.Uneven.Slab.Elliptic
