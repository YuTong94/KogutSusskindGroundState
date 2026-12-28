import KSVacuum.SpatialChannels
import KSVacuum.JoinedAverage

/-!
# Appendix B, linear lift on the actual periodic grids

The choice of lift is simultaneous for all D. The estimate here uses spatial
derivatives. The third component is the time component of the slab variable.
-/

noncomputable section
open Finset
namespace KSVacuum.Uneven

variable {n k b m N : ℕ} {x y i j : ℤ}

variable [NeZero m] [NeZero N] {g f : AxisMap k}
    (h : g.Repeats m N) (p : f.Repeats m N)


def Uniform (g f : AxisMap k) (m N : ℕ) [NeZero m] [NeZero N] : Prop :=
  let M := complexify (average g f false false N m)
  let L := readout g f N m
  ∃ (R₀ : CPlane m →ₗ[ℂ] CPlane N) (R : Channels m →ₗ[ℂ] Channels N),
    (∀ v, M (R₀ v) = v) ∧
    (∀ u, L (R u) = u) ∧
    (∀ v, cost k (R₀ v) ≤ 40000000^2 * weight v) ∧
    (∀ u, ∑ i, cost k (R u i) ≤ 40000000^2 * ∑ i, weight (u i)) ∧
    (∀ D v, L (gradient k D v) = gradient 1 D (M v)) ∧
    (∀ D v, R (gradient 1 D v) = gradient k D (R₀ v))

include h p in
theorem uniform_lift : Uniform g f m N :=
  ⟨complexify (extend g f false false m N),extension g f m N,
    complex_inverse h p false false,recover h p,complex_bound h p false false,
    scaled_bound h p,read_gradient h p,write_gradient h p⟩

theorem arbitrary (s t : Pattern n) (hb : 0 < b)
    (hs : ∀ j : ℤ, s.p (j+b*m) = s.p j + N)
    (ht : ∀ j : ℤ, t.p (j+b*m) = t.p j + N) :
    Uniform (s.axis hb) (t.axis hb) m N :=
  uniform_lift (s.repeats hb hs) (t.repeats hb ht)

theorem manuscript (s : Grid N (b*m)) (hb : 0 < b) (hn : 100 ≤ s.pitch) :
    let g := (Pattern.actual s hn).axis hb
    Uniform g g m N :=
  uniform_lift (Pattern.actual_period hb s hn) (Pattern.actual_period hb s hn)

end KSVacuum.Uneven
