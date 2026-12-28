import KSVacuum.FreeAction

/-!
# Comparison of the two terminal integrals, uniform in the closure

The input identities have the same real normalization A. A separate
scalar conversion between physical and Gaussian traces can enter Y.
-/

noncomputable section
open Real MeasureTheory
open scoped Quaternion
namespace KSVacuum.Weak
open Haar Coordinates Oscillator
variable {m N L M n : ℕ} {hm : 1 < m} {hl : 0 < L} {q : Threshold} {p : ChartScale m}
  {r : Plan L M} {x b α c I Y Z : ℝ}

structure ThermalChart (hl : 0 < L) (n : ℕ) (r : Plan L M)
    (p : ChartScale m) (x b α c I Y : ℝ) where
  τ : Fin n → Fin n
  w : GroupQ → Fin n → ℍ
  unit : ∀ g j, ‖w g j‖ = 1
  O : GroupQ → Fin n → ℍ →ₗᵢ[ℝ] ℍ
  S : GroupQ → Coordinates.Space hl (Fin n) → ℝ
  F : GroupQ → Coordinates.Space hl (Fin n) → ℝ
  measurable : ∀ g, Measurable (S g)
  maxwell : ∀ g, Maxwell hl τ (O g) x p.C (F g)
  words : ∀ g z, z ∈ domain hl r τ (w g) b x →
    WordData p b x (p.d x) (S g z) (F g z)
  A : ℝ
  physical : I = exp A * average (fun g => restricted (domain hl r τ (w g) b x)
    (chartAction hl r α (c*b/x) x (S g)))
  gaussian : exp Y = exp A * average (fun g => density (freeAction hl r α (c*b/x) x (F g)))

structure SizeBounds (p : ChartScale m) (q : Threshold) (c : ℝ) : Prop where
  strength : 4 ≤ p.C * (c/m)
  time : 2*(q.T+1) ≤ p.C
  volume : 2*(q.T+1)*m^3/c ≤ p.C

structure ChartReady (p : ChartScale m) (q : Threshold) (c x : ℝ) : Prop where
  upper : x ≤ 1
  fit : Fits m x
  scale : p.Ready x
  tail : TailReady q m c p.C lossExponent x
  mesh : c ≤ (1/32)*R x^2

theorem chart_ready (p : ChartScale m) (q : Threshold) (hc : 0 < c) :
    small (ChartReady p q c) := by
  have e := log_large (sqrt (32*c))
  apply (((fits m).and p.ready).and ((ready q m hc p.C loss_pos.le).and e)).mono
  rintro x _ hx ⟨⟨h₁,h₂⟩,h₃,h₄⟩
  have k := pow_le_pow_left₀ (sqrt_nonneg _) ((le_max_right _ _).trans h₄) 2
  rw [sq_sqrt (by positivity)] at k
  exact ⟨hx.le,h₁,h₂,h₃,by linarith⟩

theorem ThermalChart.compare (u : ThermalChart hl n r p x b α c I Y)
    (g : GridAt m hm N x b L) (hr : r.Large) (hx : 0 < x) (hc : 0 < c)
    (ha : 1/2 ≤ α) (ha' : α ≤ 1) (hcount : n ≤ 2*q.periods (c*b/x))
    (hs : SizeBounds p q c) (h : ChartReady p q c x)
    (hZ : (1-tolerance)*exp Z ≤ I) (hi : I ≤ exp Z) : |Z-Y| ≤ 1/100 := by
  have hb := g.cut.pos
  have hR := h.fit.ge
  have hδ : 0 < c*b/x := by positivity
  have hd : 32*(c*b/x) ≤ 1 := by
    have k := (mul_le_mul_of_nonneg_left g.cut.le hc.le)
    have hR' : 0 < R x := by linarith
    rw [← mul_div_assoc] at k
    have e : c*b/x ≤ 1/32 := by
      rw [div_le_iff₀ hx]
      exact k.trans ((div_le_iff₀ (by positivity)).mpr
        (by linarith only [mul_le_mul_of_nonneg_right h.mesh hx.le]))
    linarith
  have ht : Fintype.card (Fin n)*(c*b/x) ≤ p.C := by
    rw [Fintype.card_fin]
    have e := (q.time_bounds hδ).2
    unfold Threshold.rounded at e
    have en : (n:ℝ) ≤ 2*(q.periods (c*b/x):ℝ) := by exact_mod_cast hcount
    linarith only [e,hd,mul_le_mul_of_nonneg_right en hδ.le,hs.time]
  have hv : (L:ℝ)^2*Fintype.card (Fin n) ≤ p.C*R x^6 := by
    rw [Fintype.card_fin,← Nat.cast_pow,← Nat.cast_mul]
    exact (g.vertex_bound q hx hc hd hcount).trans
      (mul_le_mul_of_nonneg_right hs.volume (by positivity))
  have h₁ : 4 ≤ p.C*(c*b/x)*R x^2 := by
    rw [mul_assoc]
    exact hs.strength.trans (mul_le_mul_of_nonneg_left (mesh_lower g hx hc) p.positive.le)
  have Q (a : GroupQ) := (u.maxwell a).quadratic r hx hR ha p.positive hδ h₁
  refine averaged (Q := fun a => freeAction hl r α (c*b/x) x (u.F a))
    (x := x) hZ hi u.physical u.gaussian ?_ (fun a => (Q a).integrable) ?_
  · intro a
    exact density_comparison g hx h.upper (by linarith) ha' hδ h.scale h.fit hr (u.unit a)
      ht hv (domain_measurable hl _ _ _ _ _) (chart_measurable hl _ _ _ _ (u.measurable a))
      (u.words a)
  · intro a
    exact (Q a).relative (by positivity) (h.tail _ _ (Q a).pos.le
      (dimension_bound g hl hx hc hd hcount) (width g hx hR p.positive))

end KSVacuum.Weak
