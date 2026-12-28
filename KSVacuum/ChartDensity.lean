import KSVacuum.ChartScale

/-!
# From the terminal word action to a pointwise density comparison

The space-time action is compared only on the principal retained set.
Both pin terms and the Haar correction are computed on the explicit
independent coordinates. The omitted-action estimate and coefficient
bound remain inputs from the regular-history analysis.
-/

noncomputable section
open scoped Quaternion
open Real Set
namespace KSVacuum.Weak
open Coordinates

variable {m N L M : ℕ} {hm : 1 < m} {hl : 0 < L} {ι : Type*} [Fintype ι]
  {x b α δ : ℝ} {r : Plan L M} {τ : ι → ι} {w : ι → ℍ}
  {p : ChartScale m}

def domain (hl : 0 < L) (r : Plan L M) (τ : ι → ι) (w : ι → ℍ) (b x : ℝ) :=
  {z : Space hl ι | principal hl z ∧ Retained hl r τ w b x z}

def chartAction (hl : 0 < L) (r : Plan L M) (α δ x : ℝ) (S : Space hl ι → ℝ) (z : Space hl ι) :=
  S z + sampledPin r α δ x (spatial hl z) + volumeCost hl z

def freeAction (hl : 0 < L) (r : Plan L M) (α δ x : ℝ) (F : Space hl ι → ℝ) (z : Space hl ι) :=
  F z + linearPin r α δ x (spatial hl z)

structure WordData (p : ChartScale m) (b x : ℝ) (d : ℝ) (S F : ℝ) where
  γ : Type
  t : Terms γ
  length : t.M ≤ p.C*R x^p.k
  bounded : t.bounded d
  residual : |S - t.eval (angularLog ∘ word)/b| ≤ p.remainder x
  linear : F = t.eval List.sum/b

theorem chart_error (g : GridAt m hm N x b L) (hx : 0 < x) (ha : 0 ≤ α)
    (ha' : α ≤ 1) (hδ : 0 < δ) (hp : p.Ready x) (hr : r.Large) (hw : ∀ j, ‖w j‖ = 1)
    (ht : Fintype.card ι*δ ≤ p.C) (hc : (L:ℝ)^2*Fintype.card ι ≤ p.C*R x^6)
    {z : Space hl ι} (hz : z ∈ domain hl r τ w b x)
    {S F : Space hl ι → ℝ} (u : WordData p b x (p.d x) (S z) (F z)) :
    |chartAction hl r α δ x S z - freeAction hl r α δ x F z| ≤ tolerance := by
  obtain ⟨e₁,e₂⟩ := hz.2.to_cube hz.1 hr hw g hx hp.ge p
  have h₁ := (pin_term r hr hl hx ha ha' hδ ht (spatial hl z) (spatial_angular hl z)
    (p.nonneg hx hp.ge) e₁).trans
      ((scaled_pin p.k p.positive.le p.positive.le hx hp.ge g.count.le).trans hp.pin)
  have h₂ := (scaled_words u.t p.k p.positive.le hx hp.ge g.cut.pos g.lower.le u.length
    u.bounded).trans hp.words
  have h₃ := u.residual.trans hp.residual
  have h₄ := volume_bound z hp.radius e₂
  have h₅ : volumeCost hl z ≤ tolerance/4 := h₄.2.trans
    (le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc
      (by norm_num : (0:ℝ) ≤ 2)) (sq_nonneg _)) hp.jac)
  rw [chartAction,freeAction,u.linear,abs_le]
  rw [abs_le] at h₁ h₂ h₃
  constructor <;> linarith only [h₁,h₂,h₃,h₄.1,h₅,show 0 ≤ tolerance by unfold tolerance; norm_num]

theorem density_comparison (g : GridAt m hm N x b L) (hx : 0 < x) (hx' : x ≤ 1)
    (ha : 0 ≤ α) (ha' : α ≤ 1) (hδ : 0 < δ) (hp : p.Ready x) (hf : Fits m x)
    (hr : r.Large) (hw : ∀ j, ‖w j‖ = 1)
    (ht : Fintype.card ι*δ ≤ p.C) (hc : (L:ℝ)^2*Fintype.card ι ≤ p.C*R x^6)
    {S F : Space hl ι → ℝ} (hdom : MeasurableSet (domain hl r τ w b x))
    (hs : Measurable (chartAction hl r α δ x S))
    (h : ∀ z ∈ domain hl r τ w b x, WordData p b x (p.d x) (S z) (F z)) :
    Chart (freeAction hl r α δ x F)
      (restricted (domain hl r τ w b x) (chartAction hl r α δ x S)) x := by
  refine chart_of_error hdom hs ?_ (fun z hz =>
    chart_error g hx ha ha' hδ hp hr hw ht hc hz (h z hz))
  exact fun _ hz => ⟨principal_ball hx hx' hz,retained_ball g hl hx hf hr τ w hw hz⟩

end KSVacuum.Weak
