import KSVacuum.EllipticMinimumRows

/-!
# Positive cell forms and local control on finite unequal periodic grids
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
variable [NeZero T]
variable {S W : Fin T → Slice N} (Y : Fin T → Fields m)

structure PositiveCells (h : g.Regular m N) (p' : f.Regular m N) (hc : 0 < c)
    (e : scale c ≤ B) (γ C : ℝ) : Prop where
  estimates : CellEstimates h p' hc e γ C
  gradient : ∀ (T : ℕ) [NeZero T] (x : Site m) (u : Fin T → Nodes m),
    (assigned h p' hc e T x).mulVec (coefficients (exactField 1 u)) = 0
  trace : ∀ (T : ℕ) [NeZero T] (Y : Fin T → Fields m) (j : Site m) (t : Fin T),
    let F := 8192*B * ∑ x ∈ box 1 7 j, assignedValue h p' hc e Y x t
    ‖magneticCurl 1 m (Y t) j‖^2 ≤ F ∧
    ∀ a : Fin 3, a ≠ 2 → ‖temporalCurl a (Y t) (Y (t+1)) j‖^2 ≤ F
  exists_minimum : ∀ (T : ℕ) [NeZero T] (Y : Fin T → Fields m) (P : Fin T → Routes g f m N),
    ∃ (S : Fin T → Slice N) (A : Paths k c S), ConnectedLeast P Y A
  local_integral : ∀ (T : ℕ) [NeZero T] (Y : Fin T → Fields m) (P : Fin T → Routes g f m N)
    (S : Fin T → Slice N) (A : Paths k c S), ConnectedLeast P Y A →
      (∑ t, ∑ x, assignedValue h p' hc e Y x t = totalAction A) ∧
      ∀ x d, assignedValue h p' hc e Y x (-d) = (A d).localValue (cellSites g f N x)

theorem positive_cells (w : Rate B α) (u : α ≤ jointExponent B)
    (v : ColumnMass g m N) (b : ColumnMass f m N) :
    PositiveCells h p' hc e (α/2) (cellNormCost B α) where
  estimates _ _ x := ⟨assigned_posSemidef ..,cell_norm h p' hc e w u v b x⟩
  gradient _ _ x y := assigned_gradient h p' hc e x y
  trace _ _ X j t := assigned_trace h p' hc e X v b j t
  exists_minimum _ _ X P := ⟨_,_,connected_least h p' hc e X P⟩
  local_integral _ _ X P _ _ q :=
    ⟨connected_sum h p' hc e X P q,connected_local h p' hc e X P q⟩

/-- The constants are common to all admissible axes, including identity sampling. -/
theorem finite_axes {c₀ c₁ : ℝ} (h₀ : 0 < c₀) (h₁ : c₀ ≤ c₁) :
    ∃ γ C F : ℝ, 0 < γ ∧ 0 ≤ C ∧ 0 ≤ F ∧
    ∀ {k m N : ℕ} [NeZero m] [NeZero N] {g f : AxisMap k}
      (h : g.Regular m N) (p' : f.Regular m N) (_ : ColumnMass g m N) (_ : ColumnMass f m N)
      {c : ℝ} (q : c ∈ Set.Icc c₀ c₁),
      MinimumRows g f m N c γ C ∧
      PositiveCells h p' (h₀.trans_le q.1) (compact_parameters h₀ q 0).aspect γ F := by
  have p := h₀.trans_le h₁
  obtain ⟨α,w,u⟩ := boundary_rate (show 0 < 3/c₀+c₁ by positivity)
  refine ⟨α/2,_,_,half_pos w.pos,faceCost_nonneg w,cellNormCost_nonneg w.positive α,?_⟩
  intro k m N _ _ g f h p' v b c q
  have a := intermediate h p' (h₀.trans_le q.1) (compact_parameters h₀ q 0).aspect w u v b
  exact ⟨a.minimum _ _ _ _,positive_cells _ _ _ _ w u v b⟩

/-- Common exponential rate and uniform costs for (29) and the assigned forms of (19). -/
theorem finite_patterns {c₀ c₁ : ℝ} (h₀ : 0 < c₀) (h₁ : c₀ ≤ c₁) :
    ∃ γ C F : ℝ, 0 < γ ∧ 0 ≤ C ∧ 0 ≤ F ∧
    ∀ {m N b n : ℕ} [NeZero m] [NeZero N] (s r : Pattern n) (hb : 0 < b)
      (hs : ∀ i : ℤ, s.p (i+b*m) = s.p i + N) (hr : ∀ i : ℤ, r.p (i+b*m) = r.p i + N)
      {c : ℝ} (q : c ∈ Set.Icc c₀ c₁),
      MinimumRows (s.axis hb) (r.axis hb) m N c γ C ∧
      PositiveCells (s.regular hb hs) (r.regular hb hr) (h₀.trans_le q.1)
        (compact_parameters h₀ q 0).aspect γ F := by
  obtain ⟨γ,C,F,p,u,w,v⟩ := finite_axes h₀ h₁
  refine ⟨γ,C,F,p,u,w,?_⟩
  intro m N b n _ _ s r hb hs hr c q
  exact v _ _ (pattern_mass s hb hs) (pattern_mass r hb hr) q

theorem finite_manuscript {c₀ c₁ : ℝ} (h₀ : 0 < c₀) (h₁ : c₀ ≤ c₁) :
    ∃ γ C F : ℝ, 0 < γ ∧ 0 ≤ C ∧ 0 ≤ F ∧
    ∀ {m N b : ℕ} [NeZero m] [NeZero N] (s : Grid N (b*m)) (hb : 0 < b)
      (hn : 100 ≤ s.pitch) {c : ℝ} (q : c ∈ Set.Icc c₀ c₁),
      let f := (Pattern.actual s hn).axis hb
      MinimumRows f f m N c γ C ∧ ∃ h : f.Regular m N,
        PositiveCells h h (h₀.trans_le q.1) (compact_parameters h₀ q 0).aspect γ F := by
  obtain ⟨γ,C,F,p,u,w,v⟩ := finite_patterns h₀ h₁
  refine ⟨γ,C,F,p,u,w,?_⟩
  intro m N b _ _ s hb hn c q
  have hs : ∀ i : ℤ, (Pattern.actual s hn).p (i+b*m) = (Pattern.actual s hn).p i + N :=
    fun i => by simpa only [Pattern.actual,Nat.cast_mul] using s.knot_period i
  have a := v _ _ hb hs hs q
  exact ⟨a.1,_,a.2⟩

end KSVacuum.Uneven.Slab.Elliptic
