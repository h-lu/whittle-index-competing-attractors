module
public import Solutions.Delay.Cut

/-! Exact scalar response at the actual vector of controller widths.
This separates the D and C functions without treating a clipped
activation as evidence that all of C is active. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace Competing.Memory
variable {m p : ℕ}

theorem sum_blocks {M : Type*} [AddCommMonoid M] (f : Ctrl m → M) :
    ∑ i, f i = (∑ i ∈ Iic (d0 m), f i) + (f (c1 m) + f (c2 m)) := by
  have hs : univ = Iic (d0 m) ∪ ({c1 m,c2 m} : Finset (Ctrl m)) := by
    ext i
    simp only [mem_univ,mem_union,mem_Iic,mem_insert,mem_singleton,true_iff]
    exact or_iff_not_imp_left.mpr first_second
  have hd : Disjoint (Iic (d0 m)) ({c1 m,c2 m} : Finset (Ctrl m)) := by
    simp [disjoint_left,c1,c2,d0,Fin.le_def,Fin.ext_iff];omega
  rw [hs,sum_union hd,sum_insert (by simpa using (two_ne_one m).symm),sum_singleton]

def signalC (w g : Ctrl m → ℝ) (v : ℝ) :=
  clip (w (c1 m)) v * g (c1 m) + clip (w (c2 m)) (v - w (c1 m)) * g (c2 m)

def signalD (w g : Ctrl m → ℝ) (y : ℝ) :=
  ∑ i ∈ Iic (d0 m), clip (w i) (y-tail w i) * g i

theorem dot_parts (w g : Ctrl m → ℝ) (y : ℝ) :
    ∑ i, parts w y i * g i = signalC w g (-y) + signalD w g y := by
  rw [sum_blocks,add_comm]
  refine congrArg₂ (· + ·) ?_ (sum_congr rfl fun i hi => ?_)
  · simp [signalC,parts]
  have h : ref i = true := decide_eq_true (mem_Iic.mp hi)
  simp only [parts,h,ite_true]

theorem clip_one (v : ℝ) :
    clip (1/5) (clip 1 v) = clip (1/5) v ∧
    clip (4/5) (clip 1 v - 1/5) = clip (4/5) (v - 1/5) := by
  constructor <;> simp only [clip,min_def,max_def] <;> split_ifs <;> linarith

namespace Hardware
variable (A : Hardware m p)

def y (q : ℝ) (x : V (size m p)) := (scan m p x - q)/A.ε
def measured (x : V (size m p)) (i : Ctrl m) := widths x i / A.ε
def w (i : Ctrl m) := (A.width i:ℝ)
def g (k : Age p) (i : Ctrl m) := (A.line i k:ℝ)
def φ (k : Age p) := signalC A.w (A.g k)
def ψ (k : Age p) := signalD A.w (A.g k)
def responseAt (k : Age p) (q : ℝ) (x : V (size m p)) :=
  signalC (A.measured x) (A.g k) (-A.y q x) + signalD (A.measured x) (A.g k) (A.y q x)

namespace Legal
variable {A} (h : A.Legal) {x : V (size m p)} (q : ℝ)
include h

theorem eps_real : 0 < (A.ε:ℝ) := Rat.cast_pos.mpr h.eps

theorem cutoff : (A.ε:ℝ) * A.y q x = scan m p x - q := mul_div_cancel₀ _ h.eps_real.ne'

theorem measure : Memory.widths x = fun i => (A.ε:ℝ) * A.measured x i :=
  funext fun _ => (mul_div_cancel₀ _ h.eps_real.ne').symm

theorem measured_eq (hp : A.Preset x) : A.measured x = A.w := by
  funext i
  rw [measured,Memory.widths,hp,Hardware.w,mul_div_cancel_left₀ _ h.eps_real.ne']

theorem amount (hx : Competing.simplex x) (i) :
    usage q x i = (A.ε:ℝ) * parts (A.measured x) (A.y q x) i := by
  rw [usage_eq q hx,h.measure (x := x),← h.cutoff q (x := x),parts_scale h.eps_real]

theorem amount_eq (hx : Competing.simplex x) (hp : A.Preset x) (i) :
    usage q x i = (A.ε:ℝ) * parts A.w (A.y q x) i := by
  rw [h.amount q hx,h.measured_eq hp]

theorem c_full (hx : Competing.simplex x) (hp : A.Preset x) :
    usage q x (c1 m) + usage q x (c2 m) = (A.ε:ℝ) * clip 1 (-A.y q x) := by
  rw [active_C q hx,h.measure (x := x),h.measured_eq hp,clip_scale h.eps_real,mul_neg,h.cutoff]
  simp only [Hardware.w,h.one,h.two,neg_sub,mul_one]
  push_cast
  congr 1;ring

theorem read_usage (hx : Competing.simplex x) (k) :
    A.reading k (usage q x) = (A.ε:ℝ) * A.responseAt k q x := by
  rw [responseAt,← dot_parts,reading,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [h.amount q hx,mul_assoc]
  rfl

theorem φ_clip (k) (v) : A.φ k (clip 1 v) = A.φ k v := by
  simp only [φ,signalC,Hardware.w,h.one,h.two]
  push_cast
  rw [(clip_one v).1,(clip_one v).2]

theorem read_preset (hx : Competing.simplex x) (hp : A.Preset x) (k) :
    A.reading k (usage q x) =
      (A.ε:ℝ) * (A.φ k (clip 1 (-A.y q x)) + A.ψ k (A.y q x)) := by
  rw [h.read_usage q hx,responseAt,h.measured_eq hp,h.φ_clip]
  rfl

end Legal
end Hardware
end Competing.Memory
