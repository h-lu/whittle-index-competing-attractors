module
public import Solutions.Algorithms.Names

/-! Exact evaluation of rational-valued expressions written over the reals.
A QR certificate supplies a primitive recursive rational name from u alone. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace Competing.Alg
variable {X Y U W B : Type} [Primcodable U] [Primcodable W] [Primcodable B]
  {u : X → U} {v : Y → W} {a b : X → ℝ}

def QR (u : X → U) (a : X → ℝ) : Prop := ∃ r : X → ℚ, PR u r ∧ ∀ x, a x = r x

theorem PR.qr {f : X → ℚ} (h : PR u f) : QR u (fun x => (f x : ℝ)) :=
  ⟨_,h,fun _ => rfl⟩

theorem PR.nr {f : X → ℕ} (h : PR u f) : QR u (fun x => (f x : ℝ)) :=
  ⟨_,h.rat,fun _ => (Rat.cast_natCast _).symm⟩

namespace QR

theorem sub (ha : QR u a) (r : Y → X) (hr : PR v (fun y => u (r y))) :
    QR v (fun y => a (r y)) := by
  obtain ⟨_,h,e⟩ := ha
  exact ⟨_,h.sub r hr,fun y => e (r y)⟩

theorem congr (ha : QR u a) (h : ∀ x, a x = b x) : QR u b := funext h ▸ ha

theorem zero : QR u (fun _ => 0) := ⟨_,PR.const (0:ℚ),fun _ => by simp⟩
theorem one : QR u (fun _ => 1) := ⟨_,PR.const (1:ℚ),fun _ => by simp⟩
theorem two : QR u (fun _ => 2) := ⟨_,PR.const (2:ℚ),fun _ => by norm_num⟩
theorem four : QR u (fun _ => 4) := ⟨_,PR.const (4:ℚ),fun _ => by norm_num⟩

theorem add (ha : QR u a) (hb : QR u b) : QR u (fun x => a x + b x) := by
  obtain ⟨_,h,e⟩ := ha
  obtain ⟨_,l,f⟩ := hb
  exact ⟨_,h.add l,fun x => by simp only [e,f,Rat.cast_add]⟩

theorem minus (ha : QR u a) (hb : QR u b) : QR u (fun x => a x - b x) := by
  obtain ⟨_,h,e⟩ := ha
  obtain ⟨_,l,f⟩ := hb
  exact ⟨_,h.minus l,fun x => by simp only [e,f,Rat.cast_sub]⟩

theorem mul (ha : QR u a) (hb : QR u b) : QR u (fun x => a x * b x) := by
  obtain ⟨_,h,e⟩ := ha
  obtain ⟨_,l,f⟩ := hb
  exact ⟨_,h.mul l,fun x => by simp only [e,f,Rat.cast_mul]⟩

theorem div (ha : QR u a) (hb : QR u b) : QR u (fun x => a x / b x) := by
  obtain ⟨_,h,e⟩ := ha
  obtain ⟨_,l,f⟩ := hb
  exact ⟨_,h.div l,fun x => by simp only [e,f,Rat.cast_div]⟩

theorem eq (ha : QR u a) (hb : QR u b) : Test u (fun x => a x = b x) := by
  obtain ⟨_,h,e⟩ := ha
  obtain ⟨_,l,f⟩ := hb
  exact (h.eq l).congr fun x => by simp only [e,f,Rat.cast_inj]

theorem le (ha : QR u a) (hb : QR u b) : Test u (fun x => a x ≤ b x) := by
  obtain ⟨_,h,e⟩ := ha
  obtain ⟨_,l,f⟩ := hb
  exact (h.le l).congr fun x => by simp only [e,f,Rat.cast_le]

theorem lt (ha : QR u a) (hb : QR u b) : Test u (fun x => a x < b x) := by
  obtain ⟨_,h,e⟩ := ha
  obtain ⟨_,l,f⟩ := hb
  exact (h.lt l).congr fun x => by simp only [e,f,Rat.cast_lt]

theorem ite {p : X → Prop} [DecidablePred p] (hp : Test u p) (ha : QR u a) (hb : QR u b) :
    QR u (fun x => if p x then a x else b x) := by
  obtain ⟨_,h,e⟩ := ha
  obtain ⟨_,l,f⟩ := hb
  exact ⟨_,hp.ite h l,fun x => by simp only [e,f]; split <;> rfl⟩

theorem min (ha : QR u a) (hb : QR u b) : QR u (fun x => Min.min (a x) (b x)) :=
  (ite (ha.le hb) ha hb).congr fun _ => (min_def ..).symm

theorem max (ha : QR u a) (hb : QR u b) : QR u (fun x => Max.max (a x) (b x)) :=
  (ite (ha.le hb) hb ha).congr fun _ => (max_def ..).symm

theorem abs (ha : QR u a) : QR u (fun x => |a x|) :=
  (ha.max (zero.minus ha)).congr fun _ => by simp [abs_eq_max_neg]

theorem rational {r : X → ℚ} (ha : QR u (fun x => (r x:ℝ))) : PR u r := by
  obtain ⟨_,h,e⟩ := ha
  exact h.congr fun x => Rat.cast_injective (e x).symm

end QR

def ExactOver (u : X → U) {I : X → Type} (code : ∀ x, I x → B) (f : ∀ x, I x → ℝ) : Prop :=
  ∀ {Y W : Type} [Primcodable W] {v : Y → W} (r : Y → X) (i : ∀ y, I (r y)),
    PR v (fun y => u (r y)) → PR v (fun y => code (r y) (i y)) →
    QR v (fun y => f (r y) (i y))

theorem Enum.sumR {I : X → Type} [∀ x, Fintype (I x)] {code : ∀ x, I x → B}
    (he : Enum u code) {f : ∀ x, I x → ℝ} (hf : ExactOver u code f) :
    QR u (fun x => ∑ i, f x i) := by
  let nm := fun p : Σ x, I x => (u p.1,code p.1 p.2)
  obtain ⟨g,hg,eg⟩ := hf Sigma.fst Sigma.snd (PR.input nm).fst (PR.input nm).snd
  have h : Over u code (fun x i => g ⟨x,i⟩) := by
    rw [over_iff]
    exact hg
  exact ⟨_,he.sumQ h,fun x => by rw [Rat.cast_sum]; exact sum_congr rfl fun i _ => eg ⟨x,i⟩⟩

end Competing.Alg
