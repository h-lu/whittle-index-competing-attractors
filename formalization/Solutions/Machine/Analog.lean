module
public import Solutions.Machine.Cutoff
public import Solutions.Spectrum.Locate

/-! Bounded analog expressions, including a saturating power-of-two
amplifier. No comparison feeding the digital control depends on the
value of an analog input. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Function
namespace Competing.Calendar.Machine

variable {I J : Type} {p : Scale I} {a b : I → ℕ}
variable {X Y Z W : Type} [Reg X] [Reg Y] [Reg Z] [Reg W]
variable {x : I → X} {y : I → Y} {z : I → Z}

variable {u v : I → Analog}

@[simp] theorem clip_val (r : ℝ) : (clip r).val = read r := rfl
@[simp] theorem clip_zero : (clip 0).val = 0 := read_zero le_rfl
@[simp] theorem clip_one : (clip 1).val = 1 := read_one le_rfl

def encoded (n : ℕ) : Analog := ⟨unary n,unary_bound n⟩
def blend (a b c : ℚ) (u v : Analog) := clip (a*u.val + b*v.val+c)
def affine (a b : ℚ) (u : Analog) := clip (a*u.val+b)
def combine (u v : Analog) := clip (u.val+v.val)
def remove (u v : Analog) := clip (u.val-v.val)

theorem Fast.encoded (ha : Fast p x a) : Fast p x (fun i => Machine.encoded (a i)) :=
  ha.map (fun _ => Componentwise.input (X := ℕ) ())

theorem Simple.constant (c : ℚ) : Simple (fun _ : X => clip c) :=
  fun _ => ⟨.const c,fun _ => rfl⟩

theorem Fast.bot : Fast p x (fun _ => clip 0) := by
  simpa using (Simple.constant 0).fast p x

theorem Fast.one : Fast p x (fun _ => clip 1) := by
  simpa using (Simple.constant 1).fast p x

theorem Simple.mix {u v : X → Analog} (hu : Simple u) (hv : Simple v) (a b c : ℚ) :
    Simple (fun x => blend a b c (u x) (v x)) :=
  fun _ => Componentwise.mix a b c (hu ()) (hv ())

theorem Simple.affine {u : X → Analog} (hu : Simple u) (a b : ℚ) :
    Simple (fun x => Machine.affine a b (u x)) :=
  fun _ => Componentwise.lin a b (hu ())

theorem Fast.combine (hu : Fast p x u) (hv : Fast p x v) :
    Fast p x (fun i => Machine.combine (u i) (v i)) := by
  simpa [blend,Machine.combine] using (hu.pair hv).map (Simple.fst.mix Simple.snd 1 1 0)

theorem Fast.remove (hu : Fast p x u) (hv : Fast p x v) :
    Fast p x (fun i => Machine.remove (u i) (v i)) := by
  simpa [blend,Machine.remove,sub_eq_add_neg] using
    (hu.pair hv).map (Simple.fst.mix Simple.snd 1 (-1) 0)

theorem remove_val (u v) : (remove u v).val = max (u.val-v.val) 0 :=
  min_eq_right (max_le (by linarith [u.property.2,v.property.1]) zero_le_one)

theorem lo_form (u v) : remove u (remove u v) = min u v := by
  apply Subtype.ext
  rw [remove_val,remove_val]
  change _ = min u.val v.val
  rcases le_total u.val v.val with h|h
  · rw [max_eq_right (sub_nonpos.mpr h),sub_zero,max_eq_left u.property.1,min_eq_left h]
  rw [max_eq_left (sub_nonneg.mpr h),sub_sub_cancel,max_eq_left v.property.1,min_eq_right h]

theorem hi_form (u v) : combine v (remove u v) = max u v := by
  apply Subtype.ext
  change read (v.val + (remove u v).val) = max u.val v.val
  rw [remove_val]
  rcases le_total u.val v.val with h|h
  · rw [max_eq_right (sub_nonpos.mpr h),add_zero,read_of_mem v.property,max_eq_right h]
  rw [max_eq_left (sub_nonneg.mpr h),add_sub_cancel,read_of_mem u.property,max_eq_left h]

theorem Fast.minimum (hu : Fast p x u) (hv : Fast p x v) :
    Fast p x (fun i => min (u i) (v i)) :=
  (hu.remove (hu.remove hv)).congr fun _ => lo_form ..

theorem Fast.maximum (hu : Fast p x u) (hv : Fast p x v) :
    Fast p x (fun i => max (u i) (v i)) :=
  (hv.combine (hu.remove hv)).congr fun _ => hi_form ..

end Competing.Calendar.Machine
