module
public import Solutions.Fixed.Production

/-! Each request yields the entire encoded model. A fixed response is
eventually impossible, since even the inner left endpoint is strictly
above one half and the precision request forces it down to one half.
The final construction uses the first response once and for all. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Competing.Calendar
open Assembly Candidate

namespace Discovery
variable {I : Type} [Fintype I] {S : Spec I} {w b η r : ℚ} {c : Program}

theorem endpoint {d e : ℕ} {C : Construction d} {U : Construction e}
    (h : C.code = U.code) : C.I.left = U.I.left := by
  unfold Construction.code at h
  have he : nameQ C.I.left = nameQ U.I.left :=
    congrArg (fun a => a.2.2.1.1) (Encodable.encode_injective h)
  simpa only [Alg.read_name] using congrArg readQ he

theorem bounds_left {P : Plant S} {s : ℕ} (h : P.Pilot η r) (hw : P.w = w)
    (he : P.ε < Find.charge b s) (hl : localStructure P.model) :
    0 < P.model.I.left - 1/2 ∧ P.model.I.left - 1/2 < Find.charge b s * w := by
  have hx : (P.model.I.left:ℝ) ∈ P.model.I.closed :=
    ⟨le_rfl,(Rat.cast_lt.mpr hl.1.2.1).le⟩
  have hi := hl.2.1 hx
  have ha' := Rat.cast_lt (K := ℝ) |>.mp hi.1
  have hb' := Rat.cast_lt (K := ℝ) |>.mp hi.2
  have ha := h.ready.tuned.width
  have hz := h.ready.built.slow.pos
  have hd := distance_pos ha hz P.h
  have hu : distance P.w P.ε P.h ≤ P.ε * P.w :=
    div_le_self (mul_pos hz ha).le (one_le_pow₀ (by norm_num))
  rw [P.segment] at ha' hb'
  rw [← hw]
  have hb := mul_lt_mul_of_pos_right he ha
  unfold band at ha' hb'
  dsimp at ha' hb'
  constructor <;> linarith

theorem escapes (h : ∀ s, Output S w b η r c s) (z : ℕ) :
    ∃ n : ℕ, ∀ s ≥ n, ¬ Prints c s z := by
  by_cases hz : ∃ t : ℕ, Prints c t z
  · obtain ⟨t,ht⟩ := hz
    obtain ⟨P,hw,he,_,hp,_,hl,hc⟩ := h t
    let d := P.model.I.left - 1/2
    have hd : 0 < d := (bounds_left hp hw he hl).1
    obtain ⟨n,hn⟩ := exists_nat_gt (b*w/d)
    refine ⟨n,fun s hs hh => ?_⟩
    obtain ⟨U,hw',he',_,hp',_,hl',hc'⟩ := h s
    have hx := (bounds_left hp' hw' he' hl').2
    rw [endpoint ((hc'.unique hh).trans (hc.unique ht).symm),Find.charge,div_mul_eq_mul_div] at hx
    have hm : b*w/d < (s:ℚ)+1 := hn.trans_le
      ((Nat.cast_le.mpr hs).trans (le_add_of_nonneg_right zero_le_one))
    exact (not_lt_of_ge ((div_lt_iff₀ hd).mp hm).le)
      ((lt_div_iff₀' (by positivity)).mp hx)
  exact ⟨0,fun s _ hh => hz ⟨s,hh⟩⟩

theorem issue : ∃ (I : Type) (_ : Fintype I) (S : Spec I) (w b η r : ℚ) (c : Program),
    (∀ s : ℕ, Output S w b η r c s) ∧ ∀ z : ℕ, ∃ n : ℕ, ∀ s ≥ n, ¬ Prints c s z := by
  obtain ⟨I,i,S,h⟩ := assemble
  obtain ⟨w,b,η,r,_,_,c,hc⟩ := total h
  exact ⟨I,i,S,w,b,η,r,c,hc,escapes hc⟩

end Discovery

theorem discovered : ∃ (I : Type) (_ : Fintype I) (S : Spec I) (P : Plant S) (η r : ℝ),
    P.Pilot η r ∧ Prepared P.model ∧ localStructure P.model := by
  obtain ⟨I,i,S,w,b,η,r,c,h,_⟩ := Discovery.issue
  obtain ⟨P,_,_,_,hp,hc,hl,_⟩ := h 0
  exact ⟨I,i,S,P,η,r,hp,hc,hl⟩

end Competing.Calendar
