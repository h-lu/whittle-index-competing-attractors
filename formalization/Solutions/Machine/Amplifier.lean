module
public import Solutions.Machine.Analog

/-! Real-register arithmetic for selecting the correct open cell. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Function
namespace Competing.Calendar.Machine

variable {I J : Type} {p : Scale I} {a b : I → ℕ}
variable {X Y Z W : Type} [Reg X] [Reg Y] [Reg Z] [Reg W]
variable {x : I → X} {y : I → Y} {z : I → Z}
variable {u v : I → Analog}

def dilate (u : Analog) (n : ℕ) := clip (2^n * u.val)

theorem double_clip (x : ℝ) : read (2*read x) = read (2*x) := by
  rcases le_total x 0 with h|h
  · rw [read_zero h,mul_zero,read_zero le_rfl,read_zero (by linarith)]
  rcases le_total x 1 with hh|hh
  · rw [read_of_mem ⟨h,hh⟩]
  rw [read_one hh,read_one (by norm_num : 1 ≤ (2:ℝ)*1),read_one (by linarith)]

theorem expand (u : Analog) (n) : combine (dilate u n) (dilate u n) = dilate u (n+1) := by
  apply Subtype.ext
  simp only [combine,clip_val,← two_mul,dilate,double_clip,pow_succ']
  rw [mul_assoc]

theorem Fast.dilate (hu : Fast p x u) (ha : Fast p x a) (hs : Small p a) :
    Fast p x (fun i => Machine.dilate (u i) (a i)) := by
  refine repeatSteps (fun i n => Machine.dilate (u i) n) ha hs (hu.congr ?_)
    ((previous.combine previous).congr (fun u => expand _ _))
  intro i
  apply Subtype.ext
  simp [Machine.dilate,read_of_mem (u i).property]

def weight (s : ℕ) := clip (1/(2:ℝ)^s)

theorem weight_val (s) : (weight s).val = 1/(2:ℝ)^s :=
  read_of_mem ⟨by positivity,by rw [div_le_one (by positivity)];exact one_le_pow₀ (by norm_num)⟩

theorem Fast.weight (ha : Fast p x a) (hs : Small p a) :
    Fast p x (fun i => Machine.weight (a i)) := by
  refine repeatSteps (fun _ n => Machine.weight n) ha hs (by simpa [Machine.weight] using
    (Fast.one (x := x) (p := p))) ?_
  refine (previous.map (Simple.id.affine (1/2) 0)).congr fun u => ?_
  unfold affine
  rw [weight_val,Machine.weight,pow_succ]
  push_cast
  congr 1;ring

def pile (u : Analog) (n : ℕ) := clip (n*u.val)
theorem pile_succ (u : Analog) (n) : combine (pile u n) u = pile u (n+1) := by
  apply Subtype.ext
  simp only [combine,pile,clip_val,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
  rcases le_total (n*u.val) 1 with h|h
  · rw [read_of_mem ⟨mul_nonneg (Nat.cast_nonneg n) u.property.1,h⟩]
  rw [read_one h,read_one (show 1 ≤ 1+u.val by linarith [u.property.1]),
    read_one (by linarith [u.property.1])]

theorem Fast.pile (hu : Fast p x u) (ha : Fast p x a) (hs : Small p a) :
    Fast p x (fun i => Machine.pile (u i) (a i)) := by
  refine repeatSteps (fun i k => Machine.pile (u i) k) ha hs ?_
    ((previous.combine hu.outer).congr (fun _ => pile_succ _ _))
  simp [Machine.pile];exact bot

end Competing.Calendar.Machine
