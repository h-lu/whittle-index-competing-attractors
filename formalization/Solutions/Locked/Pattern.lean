module
public import Solutions.Locked.Setting

/-! Lift the rational locked test to every physical copy and all
quotas in the band. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace Competing.Calendar.Circuit
variable {X : Type} [Fintype X] {C : Circuit X} {on : X → Bool} {w δ : ℚ} {β : ℝ}

def state (C : Circuit X) (on : X → Bool) (w : ℚ) (β : ℝ) :=
  C.clone (C.locked on (β/w))

def schedule (C : Circuit X) (on : X → Bool) (w δ : ℚ) (β : ℝ) :=
  (C.layout.board w δ).wave β (C.state on w β)

namespace Setting
variable (h : C.Setting on)
include h

theorem drive (i : Fin C.n) :
    (C.layout.board w δ).drive β (C.state on w β) i =
      C.pre on (β/w) (C.group i) := by
  rw [Board.drive]
  simp only [Layout.board,layout,state,C.direct]
  change 1/2 - β/(w:ℝ) - _ + _ + C.send (C.clone (C.locked on (β/w))) i false = _
  rw [h.valid.cloned,pre]
  simp;rfl

theorem no_return (r) :
    ∑ i, (C.layout.W i (0,false):ℝ) * C.clone (C.locked on r) i = 0 := by
  refine sum_eq_zero fun i _ => ?_
  change (C.matrix _ _:ℝ) * C.locked on r (C.group i) = _
  rw [C.marker]
  split
  next hi => rw [hi.1,h.fire,mul_zero]
  rw [Rat.cast_zero,zero_mul]

omit h in
theorem ratio {P : Layout C.n} (h : P.Room w δ) (hq : β ∈ Set.Icc 0 ((δ:ℝ)/20)) :
    |β/(w:ℝ)| ≤ 1/10 := by
  rw [abs_div,abs_of_pos h.real,abs_of_nonneg hq.1,div_le_iff₀ h.real]
  linarith [hq.2,h.rate',h.real]

theorem pattern (hp : C.layout.Room w δ) (hq : β ∈ Set.Icc 0 ((δ:ℝ)/20)) :
    Pattern C.layout w δ β (C.state on w β) := by
  have hr := ratio hp hq
  refine ⟨h.valid.layout_valid,hp,hq,fun _ => C.bounds on hr _,h.no_return _,?_,?_⟩
  · intro i;change C.matrix _ _ = _;simp [C.marker]
  intro i
  rw [h.drive]
  exact h.exact hr _

theorem own (hp : C.layout.Room w δ) (hq : β ∈ Set.Icc 0 ((δ:ℝ)/20)) (i : Fin C.n)
    {t} (he : t ≡ slot i.succ [MOD period C.n]) :
    C.schedule on w δ β t = ((C.layout.board w δ).start i:ℝ) +
      w*C.pre on (β/w) (C.group i) := by
  have hh := (h.pattern hp hq).direct he
  dsimp only at hh
  rw [h.drive,Board.raw,show (C.layout.board w δ).lam = w from rfl,div_eq_iff hp.real.ne'] at hh
  exact (sub_eq_iff_eq_add'.mp hh).trans (by rw [mul_comm])

theorem moves (hp : C.layout.Room w δ) (hq : β ∈ Set.Icc 0 ((δ:ℝ)/20)) (i : Fin C.n)
    {t} (he : t ≡ slot i.succ [MOD period C.n]) :
    C.schedule on w δ β t = C.schedule on w δ 0 t +
      if C.group i = C.inp then -β else if C.group i = C.tape then β else 0 := by
  rw [h.own hp hq i he,h.own hp (β := 0) ⟨le_rfl,by linarith [hp.lower]⟩ i he,zero_div]
  split
  next hi => rw [hi,h.input,h.input];field_simp [hp.real.ne'];ring
  next hi =>
    split
    next ht => rw [ht,h.tape,h.tape];field_simp [hp.real.ne'];ring
    next ht => rw [h.other hi ht,h.other hi ht,add_zero]

end Setting
end Competing.Calendar.Circuit
