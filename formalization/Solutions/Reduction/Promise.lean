module
public import Solutions.Reduction.Realize
public import Mathlib.Computability.Halting

/-! Two orientations of nonhalting, with both outputs of each reduction
inside the limit-zero versus limit-one promise. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology
namespace Competing
open Alg Candidate

theorem re_pre {X Y : Type} [Primcodable X] [Primcodable Y]
    {p : Y → Prop} (hr : REPred p) {f : X → Y} (hf : Computable f) :
    REPred (fun x => p (f x)) := Partrec.comp hr hf

namespace Reduction
open Nat.Partrec.Code

def switch (v w : ℚ) (c : Program) (n : ℕ) :=
  if (evaln n c 0).isSome then w else v

theorem switch_prog (v w : ℚ) :
    ∃ f : Program → Program, Computable f ∧ ∀ c, computes (f c) (switch v w c) := by
  refine program_family (a := switch v w) ?_
  have p := PR.input (id : Program × ℕ → _)
  have e := (((p.snd.pair p.fst).pair (.const 0)).map primrec_evaln).map Primrec.option_isSome
  refine ((e.eq (.const true)).ite (.const w) (.const v)).qname.direct.to_comp

theorem switch_interval (v w : ℚ) (c : Program) :
    ((c.eval 0).Dom → targetInterval (switch v w c) = {(w:ℝ)}) ∧
    (¬(c.eval 0).Dom → targetInterval (switch v w c) = {(v:ℝ)}) := by
  have eq (z : ℚ) (h : ∀ᶠ n in atTop, switch v w c n = z) :
      targetInterval (switch v w c) = {(z:ℝ)} := by
    have ht : Tendsto (fun n => (switch v w c n:ℝ)) atTop (𝓝 (z:ℝ)) :=
      tendsto_const_nhds.congr' (h.mono fun _ he => congrArg Rat.cast he.symm)
    simp only [targetInterval,ht.liminf_eq,ht.limsup_eq,Set.Icc_self]
  constructor
  · intro hc
    obtain ⟨x,hx⟩ := Part.dom_iff_mem.mp hc
    obtain ⟨k,hk⟩ := evaln_complete.mp hx
    apply eq
    filter_upwards [eventually_ge_atTop k] with n hn
    exact ite_eq_left (Option.isSome_iff_exists.mpr ⟨x,evaln_mono hn hk⟩)
  intro hc
  refine eq _ (Eventually.of_forall fun n => ite_eq_right ?_)
  intro h
  obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp h
  exact hc (Part.dom_iff_mem.mpr ⟨x,evaln_sound hx⟩)

variable {d : ℕ} {C : Construction d}

theorem no_side (h : spectrum C) (ι : Starts d)
    {v w : ℚ} (hv : v ∈ Set.Icc (0:ℚ) 1) (hw : w ∈ Set.Icc (0:ℚ) 1) (hne : v ≠ w) :
    ¬∃ r : QCode → Prop, REPred r ∧ ∀ x, C.I.valid x →
      (C.tendsGap ι multiples v x ∨ C.tendsGap ι multiples w x) →
      (r x ↔ C.tendsGap ι multiples v x) := by
  rintro ⟨r,hr,he⟩
  obtain ⟨f,hf,hf'⟩ := switch_prog v w
  obtain ⟨g,hg,hg'⟩ := use_interval h
  apply ComputablePred.halting_problem_not_re 0
  refine (re_pre hr (hg.comp hf)).of_eq fun c => ?_
  obtain ⟨hval,ha⟩ := hg' _ _ (hf' c)
    (by intro n; unfold switch;split <;> assumption)
  have ha' := ha _ (Or.inl rfl) (along_multiples (h.2.2.1.rat hval.2)) ι
  by_cases hc : (c.eval 0).Dom
  · have ht := Arm.acc_single h.1.1 (ha'.trans ((switch_interval v w c).1 hc))
    rw [he _ hval (Or.inr ht)]
    exact iff_of_false (fun h => hne (Rat.cast_injective (tendsto_nhds_unique h ht))) (not_not.mpr hc)
  have ht := Arm.acc_single h.1.1 (ha'.trans ((switch_interval v w c).2 hc))
  rw [he _ hval (Or.inl ht)]
  exact iff_of_true ht hc

theorem promise (h : spectrum C) (ι : Starts d) :
    noRecognizer C.I.valid (C.tendsGap ι multiples 0) (C.tendsGap ι multiples 1) := by
  have hz : (0:ℚ) ∈ Set.Icc (0:ℚ) 1 := by simp
  have ho : (1:ℚ) ∈ Set.Icc (0:ℚ) 1 := by simp
  have h₀ := no_side h ι hz ho zero_ne_one
  have h₁ := no_side h ι ho hz one_ne_zero
  rw [Rat.cast_zero,Rat.cast_one] at h₀ h₁
  exact ⟨h₀,fun ⟨r,hr,he⟩ => h₁ ⟨r,hr,fun x hx hor => he x hx hor.symm⟩⟩

end Reduction
end Competing
