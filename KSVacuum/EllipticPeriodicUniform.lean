import KSVacuum.EllipticPeriodicRows

/-!
# Uniform (29) including attainment, independent word lengths, and identity sampling
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open MeasureTheory Filter LinearMap
open scoped InnerProductSpace ComplexConjugate Topology
variable {n b d k N m L : ℕ} {i j : ℤ}
namespace PeriodicGrid

open Exhaustion
open Fin.CommRing
variable {T M l : ℕ} [NeZero N] [NeZero T]
  {B c α R t H : ℝ} {a : Fin 3} {S : Fin T → Slice N} {P Q U V : Slice N}
open Exhaustion.Energy
variable [NeZero M] [NeZero L] (h : N ∣ L) (q : M ∣ L)
variable {X Y : VectorField (Rect T N M) 2} {g f : AxisMap k}
variable {g' f' : AxisMap k} {x y τ : ℤ}
variable {h : N ∣ L} {q : M ∣ L} {A : RectPath h q k c Y}
variable {r o : ℕ} [NeZero o] {i₀ : Fin 3} (J : Readback r L o)
variable [NeZero m] [NeZero l] (fam : Family g f m l N M c B α)
  (hc : 0 < c) (e : scale c ≤ B) (u : Rate B α)

def AllRows (g f : AxisMap k) (m l N M : ℕ) [NeZero m] [NeZero l] [NeZero N] [NeZero M]
    (c γ C : ℝ) :=
  ∀ {L : ℕ} [NeZero L] (h : N ∣ L) (q : M ∣ L),
    Rows g f m l h q c γ C ∧
    ∀ (T : ℕ) [NeZero T], ∃ (X : Fin T → Edge m l → VectorField (Rect T N M) 2)
      (A : ∀ d i, RectPath h q k c (X d i)), ∀ d i, Solves g f (target d i) (A d i)

include fam hc e u in
theorem Family.all_rows : AllRows g f m l N M c (α/2/2/2) (cost29 B α) := by
  intro L _ h q
  refine ⟨fam.rows hc e u h q,?_⟩
  intro T _
  have b (d : Fin T) (i : Edge m l) :
      ∃ (X : VectorField (Rect T N M) 2) (A : RectPath h q k c X), Solves g f (target d i) A :=
    fam.minimizer hc h q T i.1 d.val i.2.1.val i.2.2.val
  choose X A v using b
  exact ⟨X,A,v⟩

theorem finite_rectangles {c₀ c₁ : ℝ} (h₀ : 0 < c₀) (h₁ : c₀ ≤ c₁) :
    ∃ γ C : ℝ, 0 < γ ∧ 0 ≤ C ∧
    ∀ {N M : ℕ} [NeZero N] [NeZero M] {c : ℝ} (_ : c ∈ Set.Icc c₀ c₁),
    AllRows identityAxis identityAxis N M N M c γ C ∧
    ∀ {m l b n : ℕ} [NeZero m] [NeZero l] (s r : Pattern n) (hb : 0 < b)
      (_ : ∀ i : ℤ, s.p (i+b*m) = s.p i + N) (_ : ∀ i : ℤ, r.p (i+b*l) = r.p i + M),
      AllRows (s.axis hb) (r.axis hb) m l N M c γ C := by
  have p := h₀.trans_le h₁
  obtain ⟨α,w,v⟩ := common_rate (show 0 < 3/c₀+c₁ by positivity)
  refine ⟨_,_,half_pos (quarter_rate w).pos,cost29_nonneg w,?_⟩
  intro N M _ _ c q
  have hc := h₀.trans_le q.1
  have e := (compact_parameters h₀ q 0).aspect
  refine ⟨(unit_family hc e w v).all_rows hc e w,?_⟩
  intro m l b n _ _ s r hb hs hr
  let : NeZero b := ⟨hb.ne'⟩
  intro L _ h q
  exact (pattern_family hc e w v s r hb hs hr).all_rows hc e w h q

end PeriodicGrid

end KSVacuum.Uneven.Slab.Elliptic
