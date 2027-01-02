module
public import Solutions.Calendar.Table

/-! Delivery from one controller at an assigned lag and the
corresponding formula for arbitrary, fluctuating controller masses. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Competing.Memory
namespace Competing.Calendar
variable {n : ℕ}

def read (v : ℝ) := clip 1 v
def g₁ (v : ℝ) := read (5*v)
def g₂ (v : ℝ) := read ((5*v-1)/4)

theorem read_le (x) : read x ∈ Set.Icc (0:ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_right ..),min_le_left ..⟩

theorem read_of_mem {x} (h : x ∈ Set.Icc (0:ℝ) 1) : read x = x := by
  rw [read,clip,max_eq_left h.1,min_eq_right h.2]

theorem read_zero {x : ℝ} (h : x ≤ 0) : read x = 0 := by
  rw [read,clip,max_eq_right h,min_eq_right zero_le_one]

theorem read_one {x : ℝ} (h : 1 ≤ x) : read x = 1 := min_eq_left (h.trans (le_max_left ..))

theorem read_scale {e : ℝ} (he : 0 < e) (z) :
    e * read (z/e) = clip e z := by
  rw [read,clip_scale he,mul_one,mul_div_cancel₀ _ he.ne']

theorem c_read (v) :
    clip (1/5) v = 1/5 * g₁ v ∧
    clip (4/5) (v-1/5) = 4/5 * g₂ v := by
  rw [g₁,g₂,read,read,clip_scale (by norm_num : (0:ℝ) < 1/5),
    clip_scale (by norm_num : (0:ℝ) < 4/5)]
  constructor <;> congr 1 <;> ring

theorem c_add (v) :
    clip (1/5) v + clip (4/5) (v-1/5) = read v := by
  rw [clip_split (by norm_num) (by norm_num),show (1:ℝ)/5+4/5 = 1 by norm_num];rfl

namespace Board
variable (B : Board n)

def z (j) (y : ℝ) := read ((y-B.start j)/B.lam)
def x (s : Pos n → ℝ) (j) (y : ℝ) :=
  clip (s (gate j) / B.lam) ((y-tail s (gate j))/B.lam)

def φ (k : Step n) (v : ℝ) :=
  clip (1/5) v * B.slope true k + clip (4/5) (v-1/5) * B.slope false k

def ψ (k : Step n) (y : ℝ) :=
  ∑ i, B.lam * B.z i y * B.W.slope i k

def apparatus (ε : ℚ) (t) := (B.table.make ε t).device
def R (k : Step n) (i : Pos n) := (B.line i k:ℝ)
def w (i) := (B.width i:ℝ)

theorem first (k v) : signalC B.w (B.R k) v = B.φ k v := by
  simp [signalC,φ,R,w,B.width₁,B.width₂]

theorem second (s : Pos n → ℝ) (k y) :
    signalD s (B.R k) y =
      ∑ i, clip (s (gate i)) (y-tail s (gate i)) * B.W.slope i k := by
  rw [signalD,gate_sum _ (by simp [R]) (by simp [R])]
  simp only [R,gate_line]

theorem single {j u} (hne : j.succ ≠ u.1) (s : Pos n → ℝ) (y) :
    signalD s (B.R (wire j u)) y =
      clip (s (gate j)) (y-tail s (gate j)) * B.W j u := by
  rw [second,sum_eq_single j]
  · rw [B.W.value hne]
  · intro i _ hi
    rw [B.W.elsewhere hne hi.symm,Rat.cast_zero,mul_zero]
  simp

theorem c_sample {k} (h : k ∈ samples n) (v) :
    B.φ k v = -B.α * read v := by
  rw [φ,B.sample true h,B.sample false h,← add_mul,c_add,Rat.cast_neg,mul_comm]

theorem c_zero {k} (h : k ∉ samples n) (h0 : residue k = 0) (v) : B.φ k v = 0 := by
  simp [φ,Schedule.slope,h,h0,Schedule.off]

theorem c_opposite {k} (h : residue k = half n) (v) : B.φ k v = 0 := by
  simp [φ,B.opposite h]

theorem c_direct {k j} (h : residue k = slot (n := n) j.succ) (v) :
    B.φ k v = (B.level j * g₁ v + (if B.ext j then 12*B.lam else 0) * g₂ v)/2000 := by
  have hz := h.trans_ne (slot_pos j).ne'
  rw [φ,B.ordinary true hz,B.ordinary false hz,h,mode_direct,Schedule.off,Schedule.off,
    (c_read v).1,(c_read v).2]
  cases he : B.ext j <;> simp <;> ring

theorem c_weak {k} {j : Fin n} (h : residue k = half n + slot (n := n) j.succ) (v) :
    B.φ k v = B.η * read v / 2000 := by
  have hz : residue k ≠ 0 := h.trans_ne (by have := half_pos n;omega)
  rw [φ,B.ordinary true hz,B.ordinary false hz,h,mode_weak,Schedule.off,Schedule.off,
    ← add_mul,c_add]
  push_cast;ring

theorem c_blank {k} (h : mode n (residue k) = .other) (v) :
    B.φ k v = 2*read v/1000 := by
  rw [φ,B.blank_rate h rfl true,B.blank_rate h rfl false,← add_mul,c_add]
  push_cast;ring

variable {B}
namespace Valid
variable (h : B.Valid)
include h

theorem lam : 0 < (B.lam:ℝ) := Rat.cast_pos.mpr h.small.width

theorem weighted (i y) :
    B.lam * B.z i y = clip (B.w (gate i)) (y-tail B.w (gate i)) := by
  rw [w,width_gate,show tail B.w (gate i) = _ from B.tail_gate i,z,read_scale h.lam]

theorem measured (s : Pos n → ℝ) (i y) :
    B.lam * B.x s i y = clip (s (gate i)) (y-tail s (gate i)) := by
  rw [x,clip_scale h.lam,mul_div_cancel₀ _ h.lam.ne',mul_div_cancel₀ _ h.lam.ne']

theorem d_nominal (k y) : signalD B.w (B.R k) y = B.ψ k y := by
  simp only [B.second,ψ,h.weighted]

theorem d_wire {j : Fin n} {u : Port n} (hne : j.succ ≠ u.1) (y) :
    B.ψ (Calendar.wire j u) y = B.lam * B.z j y * B.W j u := by
  rw [← h.d_nominal,B.single hne,h.weighted]

theorem actual {ε t} (he : Memory.Table.Slow (memory n) ε) (ht : B.table.perturb t) :
    (B.apparatus ε t).φ = B.φ ∧ (B.apparatus ε t).ψ = B.ψ := by
  have hg (k) : (B.apparatus ε t).g k = B.R k :=
    funext fun i => congrArg Rat.cast ((h.fits.admissible he ht).line_eq i k)
  constructor <;> funext k y
  · rw [Hardware.φ,hg];exact B.first _ _
  rw [Hardware.ψ,hg];exact h.d_nominal _ _

end Valid
end Board
end Competing.Calendar
