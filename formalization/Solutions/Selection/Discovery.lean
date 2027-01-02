module
public import Solutions.Selection.Strict

/-! For each selected site certify a rational estimate exceeding its
error. The search uses the complete site table from Proposition 3.1. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace Competing.Alg

theorem Test.guard {X U : Type} [Primcodable U] {u : X → U} {p : X → Prop}
    (h : Test u p) {q : ∀ x, p x → Prop}
    (g : Test (fun x : Subtype p => u x.val) (fun x => q x.val x.property)) :
    Test u (fun x => ∃ hp : p x, q x hp) := by
  obtain ⟨f,hf,he⟩ := g
  have h' : Test u (fun x => f (u x)) := ⟨f,hf,fun _ => Iff.rfl⟩
  exact (h.and h').congr fun x =>
    ⟨fun ⟨hp,hq⟩ => ⟨hp,(he ⟨x,hp⟩).mp hq⟩,fun ⟨hp,hq⟩ => ⟨hp,(he ⟨x,hp⟩).mpr hq⟩⟩

namespace Discovery

abbrev Item := ℕ × RateArg.Ticket
def tol (n : ℕ) : ℚ := 1/(n+1:ℚ)
theorem tol_pos (n : ℕ) : 0 < tol n := by unfold tol; positivity

structure Found where
  p : Quota
  w : Witness
  ok : test p w

namespace Found
variable (u : Found)

def data := (u.p.data,u.w)
def rated : Rated := ⟨u.p.toInstance,.point u.p.q,
  ⟨u.p.pos,u.p.lt,(sound _ _ u.ok).1⟩⟩
def site := sitesR u.p.d u.w.1 u.w.2.1

theorem exactSites (x) : u.p.A.real.chain u.p.q x ↔ ∃ i, x = u.site i :=
  u.ok.1.exact u.p.good.1 (quota u.p) (u.ok.2.sound u.p.good.1) x

theorem recurrent (i) : u.p.A.real.chain u.p.q (u.site i) :=
  (u.exactSites _).mpr ⟨i,rfl⟩

def arg (i : Fin u.w.1) (n : ℕ) : RateArg :=
  ⟨⟨u.rated,tol n,tol_pos n⟩,u.p.q,siteTable u.p.d u.w.1 u.w.2.1 i,
    Set.mem_singleton _,(u.recurrent i).1⟩

def positive (i) (v : Item) :=
  (u.arg i v.1).test v.2 ∧ tol v.1 < RateArg.value v.2

theorem iff_positive (i) :
    (∃ v, u.positive i v) ↔ 0 < u.p.A.real.rate u.p.q (u.site i) := by
  have hh (n : ℕ) (t) (ht : (u.arg i n).test t) :
      |(RateArg.value t:ℝ) - u.p.A.real.rate u.p.q (u.site i)| ≤ (tol n:ℝ) :=
    (u.arg i n).sound t ht
  constructor
  · rintro ⟨⟨n,t⟩,ht,hv⟩
    have hp : (tol n:ℝ) < (RateArg.value t:ℝ) := Rat.cast_lt.mpr hv
    linarith [abs_le.mp (hh n t ht)]
  · intro h
    obtain ⟨n,hn⟩ := (meshError_tendsto.eventually (gt_mem_nhds (half_pos h))).exists
    obtain ⟨t,ht⟩ := (u.arg i n).complete
    refine ⟨(n,t),ht,(Rat.cast_lt (K := ℝ)).mp ?_⟩
    have he : (tol n:ℝ) = meshError n := by simp [tol,meshError]
    change (tol n:ℝ) < (RateArg.value t:ℝ)
    linarith [abs_le.mp (hh n t ht)]

def verifies (b : Bool) (l : List Item) := ∀ i,
  u.p.A.real.selectSite u.p.q b (u.site i) → u.positive i (l.getD i.val default)

theorem iff_verifies (b : Bool) :
    (∃ l, u.verifies b l) ↔ u.p.A.real.strictRates u.p.q b := by
  constructor
  · rintro ⟨l,hl⟩ x hx hp
    obtain ⟨i,rfl⟩ := (u.exactSites x).mp hx
    exact (u.iff_positive i).mp ⟨_,hl i hp⟩
  · intro h
    have hv (i) : ∃ v, u.p.A.real.selectSite u.p.q b (u.site i) → u.positive i v := by
      by_cases hi : u.p.A.real.selectSite u.p.q b (u.site i)
      · obtain ⟨v,hv⟩ := (u.iff_positive i).mpr (h _ (u.recurrent i) hi)
        exact ⟨v,fun _ => hv⟩
      exact ⟨default,fun hh => (hi hh).elim⟩
    choose f hf using hv
    refine ⟨List.ofFn f,fun i hi => ?_⟩
    rw [List.getD_eq_getElem?_getD,List.getElem?_ofFn,dite_eq_left i.isLt]
    exact hf i hi

end Found
end Discovery
end Competing.Alg
