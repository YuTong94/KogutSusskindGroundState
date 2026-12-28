import KSVacuum.TaperedFace

/-!
# Gauge invariance on a grid of square faces

The index sets can include temporal links. Only the incidences
around individual faces are used.
-/

noncomputable section
open Set NormedSpace
open scoped Quaternion
namespace KSVacuum.Bands.Geometry
open Haar

variable {r s t d e : ℝ} {u v : GroupQ}

variable {ι V : Type} {U W : ι → GroupQ} {b : ι → ℝ}

variable {A B : Set ι}

structure Grid (V ι : Type) where
  src : ι → V
  dst : ι → V
  faces : Set (Face ι)
  start : ∀ f ∈ faces, src f.a = src f.c
  endpt : ∀ f ∈ faces, dst f.b = dst f.d
  one : ∀ f ∈ faces, dst f.a = src f.b
  two : ∀ f ∈ faces, dst f.c = src f.d

namespace Grid
variable (G : Grid V ι)

def act (g : V → GroupQ) (U : ι → GroupQ) (i : ι) :=
  g (G.src i) * U i * (g (G.dst i))⁻¹

def regular (U : ι → GroupQ) (d : ℝ) :=
  ∀ f ∈ G.faces, f.error U ≤ d

def vertices (A : Set ι) := G.src '' A ∪ G.dst '' A

theorem pair (g : V → GroupQ) {i j : ι} (e : G.dst i = G.src j) :
    G.act g U i * G.act g U j = g (G.src i) * (U i * U j) * (g (G.dst j))⁻¹ := by
  simp only [act,e]
  group

theorem gauge_face (g : V → GroupQ) (U : ι → GroupQ) {f : Face ι} (h : f ∈ G.faces) :
    f.error (G.act g U) = f.error U := by
  rw [Face.error,G.pair g (G.one f h),G.pair g (G.two f h),G.start f h,G.endpt f h,
    map_mul,map_mul (f := reprQ) (g _ * (U f.c * U f.d)),norm_diff_mul (repr_unit _),
    map_mul,map_mul (f := reprQ) (g _),norm_mul_diff (repr_unit _)]
  rfl

theorem gauge (g : V → GroupQ) (h : G.regular U d) : G.regular (G.act g U) d :=
  fun f hf => (G.gauge_face g U hf).trans_le (h f hf)

theorem restore {g m : V → GroupQ} {i : ι} (a : m (G.src i) = g (G.src i))
    (b : m (G.dst i) = g (G.dst i)) (h : W i = G.act g U i) :
    G.act m⁻¹ W i = U i := by
  simp only [act,Pi.inv_apply,a,b,h]
  group

theorem margin (h : G.regular U d)
    (b : ∀ i, ‖reprQ (W i) - reprQ (U i)‖ ≤ r) :
    G.regular W (d+4*r) :=
  fun f hf => (f.perturb (fun i _ => b i)).trans (by linarith [h f hf])

end Grid
end KSVacuum.Bands.Geometry
