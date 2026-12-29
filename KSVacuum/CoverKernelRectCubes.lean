import KSVacuum.CoverKernelRectEnlarge
import KSVacuum.CoverKernelRectRound
import KSVacuum.RegularUpperTilePressure

/-!
# Common uniform-input data on the two pressure-comparison cubes
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas Linearized TreeChart TreeChart.Series
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms

namespace RectPlan
open RunPlan MicroSlice MicroSlice.Tile

variable {m j q : ℕ}
variable {c B β : ℝ} (hc : 0 < c) (sf : scale c ≤ B)
  (r₀ : Elliptic.Rate B β) (small : 2*β ≤ jointExponent B)
variable {τ D α A ρ H L b y z : ℝ} {R : ℕ} {G : Entries}
  {W : Finset (Σ k : ℕ, Window k)}
variable {U U₀ : ℝ} {hm : 0 < m}

def CubicInputs (m : ℕ) (hm : 0 < m) (α A ρ H S : ℝ) (G : Entries)
    (z b y U : ℝ) : Prop :=
  ∀ {q j : ℕ} [NeZero (q*m^(j+1))] (a : RunPlan (q*m^(j+1)) q q m m j),
    PressureCube q (m^(j+1)) z y U → spacing m m z (j+1) ≤ b →
    (a.run hc sf r₀ small).UniformInputs (standardWindows m hm) α A ρ H S G (spacing m m z)

theorem cube_length (m j q : ℕ) (z : ℝ) :
    q * spacing m m z (j+1) = ((q*m^(j+1):ℕ):ℝ)*z := by
  rw [spacing,Nat.cast_mul,Nat.cast_pow,pow_succ]
  ring

variable (t : RunPlan.Reflects m hc sf r₀ small)
  (d : Budget (standardWindows m hm) R B β τ D α A ρ c H L b y)
  (seed : Seed B β τ D ρ c z H L y)
  (h : TailReady (manyRate (standardWindows m hm) R ρ c B) ((2*U₀)^3) b)
  (p : 0 < α) (hρ : 0 < ρ) (g : 200 ≤ R) (big : U ≤ U₀)
include t d seed h p hρ g big

theorem Seed.cubes :
    ∃ G S, CubicInputs hc sf r₀ small m hm α A ρ H S G z b y U := by
  obtain ⟨G,S,a₀,f⟩ := seed.start
  refine ⟨G,S,?_⟩
  intro q j _ a u e
  have x : q*m^(j+1) = q*m^j*m := by rw [pow_succ,mul_assoc]
  have eq : q*m*m^j = q*m^(j+1) := by rw [pow_succ',mul_assoc]
  let : NeZero (q*m*m^j) := ⟨by rw [eq]; exact NeZero.ne _⟩
  have l := u.low
  obtain ⟨inv,start,offset⟩ := f _ _ (q*m*m^j) hc sf r₀ small l l (by rw [eq]; exact l)
  have y₀ : y ≤ q*spacing m m z (j+1) := by
    rw [cube_length]
    have e₀ := seed.pos
    have k : 0 ≤ ((q*m^(j+1):ℕ):ℝ)*z := by positivity
    linarith only [l,k]
  have w := a.uses hc sf r₀ small
  have it := d.runs _ w _ (a.spacings hc sf r₀ small z) seed.pos e
    (a.final_length hc sf r₀ small y₀ y₀) G inv a₀
  obtain ⟨J,P,F,hf⟩ := t a x u.count u.count seed.pos hρ seed.bound R g
  have k := manyRate_pos (standardWindows m hm) R hρ hc r₀.positive
  have e₀ := seed.pos
  have b₀ : 0 ≤ 2*U₀ := (le_trans (by positivity : 0 ≤ ((q*m^(j+1):ℕ):ℝ)*z) u.high).trans
    (mul_le_mul_of_nonneg_left big zero_le_two)
  refine ⟨it.withMoments p (Nat.succ_pos _) seed.pos d.moments e,w,seed.bound,seed.nonneg,
    hρ,start,R,L,(2*U₀)^3,J,P,F,g,?_,offset,d.uniform k (pow_nonneg b₀ 3) h e,hf⟩
  rw [a.retained_sites,Nat.sub_self,pow_zero]
  have v := pow_le_pow_left₀ (by positivity : 0 ≤ ((q*m^(j+1):ℕ):ℝ)*z)
    (u.high.trans (mul_le_mul_of_nonneg_left big zero_le_two)) 3
  rw [← cube_length] at v
  exact le_trans (le_of_eq (by ring)) v

end RectPlan

end KSVacuum.Haar.Forest.Rect.Mesh
