import KSVacuum.WeakMaxwellTrace

/-!
# Matrix transports before and after each smoothed reduction
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Physical.FixedBox.Fundamental

open UniformGap.MatrixModel Haar
open scoped ComplexConjugate

abbrev LinksMat := Site → Axis → Mat

def imageOf (U : Links) : LinksMat := fun v i => encode (U v i)

def along (A : LinksMat) (v : Site) (i : Axis) : ℕ → Mat
  | 0 => 1
  | n+1 => along A v i n * A (move v i n) i

def signed (A : LinksMat) (v : Site) (i : Axis) (a : ℤ) :=
  if 0 ≤ a then along A v i a.toNat
  else star (along A (move v i a) i (-a).toNat)

def connect (A : LinksMat) (v s : Site) :=
  signed A v .x s.1 * signed A (move v .x s.1) .y s.2

def transport (A : LinksMat) (v : Site) (i : Axis) (a : ℤ) (s : Site) :=
  connect A v s * signed A (v+s) i a * star (connect A (move v i a) s)

variable (U : Links) (v s : Site) (i : Axis) (a : ℤ)

theorem along_image (n : ℕ) : along (imageOf U) v i n = encode (segment U v i n) := by
  induction n with
  | zero => rw [along,segment,encode_one]
  | succ n h => rw [along,segment,encode_mul,h]; rfl

theorem signed_image : signed (imageOf U) v i a = encode (line U v i a) := by
  unfold signed line
  split
  · exact along_image ..
  · rw [along_image,encode_star]

theorem connect_image : connect (imageOf U) v s = encode (connector U v s) := by
  rw [connect,connector,signed_image,signed_image,encode_mul]

theorem transport_image :
    transport (imageOf U) v i a s = encode (detour U v i a s) := by
  rw [transport,detour,connect_image,signed_image,connect_image,encode_mul,
    encode_mul,encode_star]

variable {N K : ℕ} (g : Grid N K)

def average (A : LinksMat) (v : Site) (i : Axis) :=
  avg (fun t : Sample g.pitch => transport A (g.anchor v) i (g.span v i) (offset t))

theorem average_image : average g (imageOf U) v i = encode (g.mean U v i) := by
  simp only [average,Grid.mean,transport_image,avg,map_smul,map_sum]

end KSVacuum.Physical.FixedBox.Fundamental
