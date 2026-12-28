import KSVacuum.EllipticColumnPath

/-!
# The electric pointwise and magnetic square estimates on actual finite tori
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
variable [NeZero T]
variable {R : ℝ}

def separation (k : ℕ) (y z : Site N) (d : Fin T) :=
  (PlaneGrid N).d y z / k + timeDistance d

omit [NeZero N] [NeZero T] in
theorem expose (k : ℕ) (y z : Site N) (d : Fin T) {x : ℝ}
    (h : exp (profile k α y z) * x ≤ H * exp (-α * timeDistance d)) :
    x ≤ H * exp (-(α * separation k y z d)) := by
  rw [mul_comm] at h
  apply (le_div_iff₀ (exp_pos _)).mpr h |>.trans_eq
  rw [mul_div_assoc,← exp_sub,separation,profile]
  ring_nf

theorem column_magnetic (r : Rate B α) (l : α ≤ jointExponent B)
    (v : ColumnMass g m N) (b : ColumnMass f m N)
    (d : Fin T) (ht : t ∈ Set.Icc (0:ℝ) 1) (z : Site N) (q : 1 ≤ (k:ℝ)*R) (u : R ≤ 1) :
    window (box k R z) (columnMagnetic h p' hc e i d t) ≤
      columnCost B * R * loss R * exp (-(α * separation k (anchor g f N i.2) z d)) := by
  have a := (column_bounds h p' hc e i r l v b d ht).1 q u z
  rw [cut_norm] at a
  exact expose _ _ _ _ (a.trans_eq (by ring))

theorem column_electric (r : Rate B α) (l : α ≤ jointExponent B)
    (v : ColumnMass g m N) (b : ColumnMass f m N)
    (d : Fin T) (ht : t ∈ Set.Icc (0:ℝ) 1) (z : Site N) (a : Fin 3) :
    (k:ℝ) * ‖columnElectric h p' hc e i d t a z‖ ≤
      columnCost B * exp (-(α * separation k (anchor g f N i.2) z d)) := by
  have w := (column_bounds h p' hc e i r l v b d ht).2 a z
  have hk : 0 < (k:ℝ) := by have := g.large; positivity
  rw [le_div_iff₀ hk] at w
  apply expose
  exact le_trans (le_of_eq (by ring)) w

omit [NeZero T] in
theorem column_force (r : Rate B α) (l : α ≤ jointExponent B)
    (v : ColumnMass g m N) (b : ColumnMass f m N)
    (d : Fin T) (z : Site N) (a : Fin 3) :
    (k:ℝ) * ‖(sampled h p' hc e i 0 d).force (a,z)‖ ≤
      boundaryCost B * exp (-(α * separation k (anchor g f N i.2) z d)) := by
  have w := (sampled_boundary h p' hc e r l v b i 0 d).force a z
  have hk : 0 < (k:ℝ) := by have := g.large; positivity
  rw [le_div_iff₀ hk] at w
  apply expose
  change exp _ * ((k:ℝ) * ‖component a N (sampled h p' hc e i 0 d).force z‖) ≤ _
  exact le_trans (le_of_eq (by ring)) w

def CurlEstimates (h : g.Regular m N) (p' : f.Regular m N) (hc : 0 < c) (e : scale c ≤ B)
    (α : ℝ) :=
  ∀ (T : ℕ) [NeZero T] (d : Fin T) (i : Link m) (z : Site N),
    let w := exp (-(α * separation k (anchor g f N i.2) z d))
    (∀ a, (k:ℝ) * ‖(sampled h p' hc e i 0 d).force (a,z)‖ ≤ boundaryCost B * w) ∧
    ∀ t ∈ Set.Icc (0:ℝ) 1,
      (∀ a, (k:ℝ) * ‖columnElectric h p' hc e i d t a z‖ ≤ columnCost B*w) ∧
      ∀ R : ℝ, 1 ≤ (k:ℝ)*R → R ≤ 1 →
        window (box k R z) (columnMagnetic h p' hc e i d t) ≤ columnCost B * R * loss R * w

theorem curl_estimates (r : Rate B α) (l : α ≤ jointExponent B)
    (v : ColumnMass g m N) (b : ColumnMass f m N) : CurlEstimates h p' hc e α := by
  intro T _ d i z
  exact ⟨column_force h p' hc e i r l v b d z, fun _ ht =>
    ⟨column_electric h p' hc e i r l v b d ht z,fun _ q u =>
      column_magnetic h p' hc e i r l v b d ht z q u⟩⟩

theorem curl_patterns {b n : ℕ} (s r : Pattern n) (hb : 0 < b)
    (hs : ∀ i : ℤ, s.p (i+b*m) = s.p i + N) (hr : ∀ i : ℤ, r.p (i+b*m) = r.p i + N)
    {c₀ c₁ : ℝ} (h₀ : 0 < c₀) (u : c ∈ Set.Icc c₀ c₁) :
    let B := 3/c₀+c₁
    ∀ α, Rate B α → α ≤ jointExponent B →
      CurlEstimates (s.regular hb hs) (r.regular hb hr) (h₀.trans_le u.1)
        (compact_parameters h₀ u 0).aspect α :=
  fun _ w l => curl_estimates _ _ _ _ w l (pattern_mass s hb hs) (pattern_mass r hb hr)

end KSVacuum.Uneven.Slab.Elliptic
