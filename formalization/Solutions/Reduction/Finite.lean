module
public import Solutions.Reduction.Signal
public import Solutions.Lemma2_2

/-! The actual finite gap and priority reward are computable on all
encoded schedules in the two decision interfaces. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Competing
open Alg Encodable
variable {X Y Z : Type} [Primcodable X] [Primcodable Y] [Primcodable Z]

theorem printed_total {f : X → Y} {c : Program} {g : X → Z}
    (hf : Computable f) (h : ∀ x, Prints c (f x) (g x)) : Computable g :=
  Computable.encode_iff.mp <| (Nat.Partrec.Code.eval_part.comp
    (Computable.const c) (Computable.encode.comp hf)).of_eq_tot h

theorem computed_rat {v : X → ℝ} {f : X → Y} {c : Program}
    (hf : Computable f) (h : ∀ x, ∃ r : ℚ, Prints c (f x) (nameQ r) ∧ v x = r) :
    ∃ r : X → ℚ, Computable r ∧ ∀ x, v x = r x := by
  choose r hr he using h
  have hc : Computable (fun x => nameQ (r x)) := printed_total hf hr
  exact ⟨r,(Alg.read.to_comp.comp hc).of_eq (fun x => read_name _),he⟩

namespace Reduction
def spec (b : Budget) := (b.N,b.K)

theorem pr_budget : Primrec₂ (fun n k => spec (budget n k)) := by
  have p := PR.input (id : ℕ × ℕ → _)
  have h := ((PR.const 0).nlt p.snd).and (p.snd.nlt p.fst)
  refine Primrec₂.mk <| (h.ite p (.const (2,1))).direct.of_eq ?_
  rintro ⟨n,k⟩
  simp only [id,budget]
  split <;> rfl

def named (B : Schedule) := Computable
    (fun p : QCode × ℕ => spec (B (readQ p.1) p.2))

theorem multiples_named : named multiples := by
  have p := PR.input (id : QCode × ℕ → _)
  have n := p.snd.nadd (.const 1)
  have q := p.fst.qread
  exact ((n.nmul (q.map den)).bin
    (n.nmul ((q.map num).map Alg.toNat)) pr_budget).direct.to_comp

theorem rule_named {K : RuleCode} (h : Computable K) : named (byRule K) :=
  pr_budget.to_comp.comp Computable.snd (h.comp
    (((name.comp Alg.read).to_comp.comp Computable.fst).pair Computable.snd))

variable {d : ℕ} {A : RationalArm d} {B : Schedule}

theorem eval_values (hA : A.good) (hb : named B) (ι : Starts d) :
    ∃ g w : QCode × ℕ → ℚ, Computable g ∧ Computable w ∧
      ∀ x n, gapSeq A.real ι (B (readQ x)) n = g (x,n) ∧
        rewardSeq A.real ι (B (readQ x)) n = w (x,n) := by
  let b := fun x : QCode × ℕ => B (readQ x.1) x.2
  let input := fun x => (A.code,(b x).N,(b x).K)
  have hi : Computable input := (Computable.const A.code).pair hb
  obtain ⟨c,_,hc⟩ := Solution.proves_lemma2_2
  obtain ⟨p,hp⟩ := priority_machine
  have hh (x) : ∃ q : ℚ, Prints c (input x) (nameQ q) ∧ A.real.hard (b x) (ι (b x)) = q := by
    obtain ⟨v,_,_,hv,_,he⟩ := (hc _ _ hA).1 (b x)
    exact ⟨v,hv,(he _).1⟩
  have hw (x) : ∃ q : ℚ, Prints p (input x) (nameQ q) ∧ A.real.wValue (b x) (ι (b x)) = q := by
    obtain ⟨v,hv,he⟩ := hp _ _ hA (b x)
    exact ⟨v,hv,he _⟩
  obtain ⟨r,hr,er⟩ := computed_rat hi hh
  obtain ⟨w,hw,ew⟩ := computed_rat hi hw
  refine ⟨_,w,subQ.to_comp.comp hr hw,hw,fun x n => ⟨?_,ew (x,n)⟩⟩
  rw [Rat.cast_sub,← er,← ew]
  rfl

end Reduction
end Competing
