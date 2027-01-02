module
public import Solutions.Foundations
public import Solutions.Algorithms.Enumerate

/-! A uniform reduction from an arbitrary computable three-quantifier
matrix to rational sequences. The index of an output codes a row i, a
length n and the first finite certificate excluding the first n witnesses.
Thus no computable bound on stabilization is required. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology Encodable
namespace Competing

theorem Computable_program {X Y : Type} [Primcodable X] [Primcodable Y]
    {f : X → Y} (hf : Computable f) :
    ∃ c : Program, ∀ x, Prints c x (f x) := by
  obtain ⟨c,hc⟩ := Alg.program_of_part (f := fun x => Part.some (f x)) hf
  exact ⟨c,fun x => by unfold Prints;rw [hc];simp⟩

theorem program_family {X : Type} [Primcodable X]
    {a : X → ℕ → ℚ} (h : Computable (fun p : X × ℕ => nameQ (a p.1 p.2))) :
    ∃ f : X → Program, Computable f ∧ ∀ x, computes (f x) (a x) := by
  obtain ⟨c,hc⟩ := Computable_program h
  refine ⟨_,Nat.Partrec.Code.primrec₂_curry.to_comp.comp (Computable.const c)
    Computable.encode,fun x n => ?_⟩
  have he := hc (x,n)
  unfold Prints at *
  rw [Nat.Partrec.Code.eval_curry,← encode_prod_val]
  exact he

namespace Reduction
open Alg Nat.Partrec.Code
open scoped Classical

abbrev MatrixCode := ℕ × ℕ × ℕ × ℕ

theorem primitive_matrix {p : ℕ → Prop} (hp : pi03 p) :
    ∃ D : MatrixCode → Prop, PrimrecPred D ∧
      ∀ e, p e ↔ ∀ i, ∃ j, ∀ k, D (e,i,j,k) := by
  obtain ⟨P,hP,he⟩ := hp
  obtain ⟨c,hc⟩ := Computable_program hP.decide
  let D := fun v : MatrixCode =>
    evaln v.2.2.2.unpair.2 c (encode (v.1,v.2.1,v.2.2.1,v.2.2.2.unpair.1)) ≠ some (encode false)
  have hd : PrimrecPred D := by
    have v := PR.input (id : MatrixCode → _)
    have w := v.snd.snd.snd.map Primrec.unpair
    have a := v.fst.pair (v.snd.fst.pair (v.snd.snd.fst.pair w.fst))
    exact ((((w.snd.pair (.const c)).pair a.enc).map primrec_evaln).eq
      (.const (some (encode false)))).not.direct
  refine ⟨D,hd,fun e => ?_⟩
  rw [he]
  refine forall_congr' fun i => exists_congr fun j => ⟨?_,?_⟩
  · intro h k hk
    have hu := hc (e,i,j,k.unpair.1)
    rw [decide_eq_true (h _)] at hu
    have he' : encode false = encode true := Part.mem_unique (evaln_sound hk) hu
    exact Bool.false_ne_true (encode_injective he')
  intro h k
  by_contra hn
  have hu := hc (e,i,j,k)
  rw [decide_eq_false hn] at hu
  obtain ⟨t,ht⟩ := evaln_complete.mp hu
  apply h (Nat.pair k t)
  simp only [Nat.unpair_pair]
  exact ht

variable (D : MatrixCode → Prop)
def ruled (e i n s : ℕ) := ∀ j : Fin n, ∃ k : Fin s, ¬D (e,i,j.val,k.val)

def event (e i n s : ℕ) := ruled D e i n s ∧ ∀ t : Fin s, ¬ruled D e i n t.val

def spike (e l : ℕ) : ℚ :=
  let z := l.unpair
  if event D e z.1 z.2.unpair.1 z.2.unpair.2 then 1 / ((z.1 : ℚ)+1) else 0

variable {D} {X U : Type} [Primcodable U] {u : X → U} {e i n s : X → ℕ}

theorem test_ruled (hd : PrimrecPred D) (he : PR u e) (hi : PR u i) (hn : PR u n) (hs : PR u s) :
    Test u (fun x => ruled D (e x) (i x) (n x) (s x)) := by
  unfold ruled
  apply hn.enumFin.all
  intro Y V _ v r j hr hj
  apply (hs.sub r hr).enumFin.ex
  intro Z W _ w t k ht hk
  have arg := (((he.sub r hr).sub t ht).pair (((hi.sub r hr).sub t ht).pair
    ((hj.sub t ht).pair hk)))
  exact ((show Test id D from ⟨_,hd,fun _ => Iff.rfl⟩).sub _ arg).not

theorem pr_spike (hd : PrimrecPred D) :
    Primrec (fun x : ℕ × ℕ => nameQ (spike D x.1 x.2)) := by
  have p := PR.input (id : ℕ × ℕ → _)
  have a := p.snd.map Primrec.unpair
  have i := a.fst
  have n := (a.snd.map Primrec.unpair).fst
  have s := (a.snd.map Primrec.unpair).snd
  have h : Test id (fun x : ℕ × ℕ =>
      event D x.1 x.2.unpair.1 x.2.unpair.2.unpair.1 x.2.unpair.2.unpair.2) := by
    refine (test_ruled hd p.fst i n s).and ?_
    apply s.enumFin.all
    intro Y V _ v r j hr hj
    exact (test_ruled hd (p.fst.sub r hr) (i.sub r hr) (n.sub r hr) hj).not
  exact (h.ite ((PR.const (1:ℚ)).div (i.rat.add (.const 1))) (.const 0)).qname.direct

theorem spike_unit (D : MatrixCode → Prop) (e : ℕ) : unitSequence (spike D e) := by
  intro l
  unfold spike
  dsimp only
  split
  · exact ⟨by positivity, (div_le_one (by positivity)).2 (by simp)⟩
  simp

variable {e₀ i₀ n₀ s₀ t₀ : ℕ}

theorem event_unique (h : event D e₀ i₀ n₀ s₀) (g : event D e₀ i₀ n₀ t₀) :
    s₀ = t₀ := by
  rcases lt_trichotomy s₀ t₀ with hst|hst|hst
  · exact (g.2 ⟨s₀,hst⟩ h.1).elim
  · exact hst
  exact (h.2 ⟨t₀,hst⟩ g.1).elim

theorem row_done (h : ∃ j, ∀ k, D (e₀,i₀,j,k)) :
    ∀ᶠ l : ℕ in atTop, l.unpair.1 = i₀ → ¬event D e₀ i₀ l.unpair.2.unpair.1 l.unpair.2.unpair.2 := by
  obtain ⟨j,hj⟩ := h
  have aux : ∀ᶠ l in atTop, ∀ n : Fin (j+1), ∀ s, event D e₀ i₀ n s →
      l ≠ Nat.pair i₀ (Nat.pair n s) := by
    apply eventually_all.2
    intro n
    by_cases he : ∃ s, event D e₀ i₀ n s
    · obtain ⟨s,hs⟩ := he
      filter_upwards [eventually_gt_atTop (Nat.pair i₀ (Nat.pair n s))] with l hl t ht
      rw [event_unique ht hs]
      exact hl.ne'
    exact Eventually.of_forall fun _ _ ht => (he ⟨_,ht⟩).elim
  filter_upwards [aux] with l hl hi he
  have hn : l.unpair.2.unpair.1 < j+1 := by
    by_contra! h
    obtain ⟨k,hk⟩ := he.1 ⟨j,h⟩
    exact hk (hj _)
  apply hl ⟨_,hn⟩ _ he
  dsimp only
  rw [Nat.pair_unpair,← hi,Nat.pair_unpair]

theorem row_infinite (h : ¬∃ j, ∀ k, D (e₀,i₀,j,k)) (n : ℕ) :
    ∃ s, event D e₀ i₀ n s := by
  push Not at h
  have hr : ∀ᶠ s in atTop, ruled D e₀ i₀ n s := by
    unfold ruled
    apply eventually_all.2
    intro j
    obtain ⟨k,hk⟩ := h j.val
    exact (eventually_gt_atTop k).mono fun s hs => ⟨⟨k,hs⟩,hk⟩
  have he := hr.exists
  exact ⟨Nat.find he,Nat.find_spec he,fun t => Nat.find_min he t.isLt⟩

theorem spike_yes (h : ∀ i, ∃ j, ∀ k, D (e₀,i,j,k)) :
    Tendsto (fun l => (spike D e₀ l:ℝ)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.1
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds hε))
  filter_upwards [eventually_all.2 (fun i : Fin N => row_done (h i))] with l hl
  rw [Real.dist_eq, sub_zero,abs_of_nonneg (by exact_mod_cast (spike_unit D e₀ l).1)]
  unfold spike
  dsimp only
  split
  · rename_i he
    have hn : N ≤ l.unpair.1 := le_of_not_gt fun hn => hl ⟨_,hn⟩ rfl he
    push_cast
    exact hN _ hn
  · simpa

theorem spike_zero (D : MatrixCode → Prop) (e : ℕ) :
    ∃ᶠ l in atTop, (spike D e l:ℝ) = 0 := by
  refine frequently_atTop.2 fun N => ⟨Nat.pair 0 (Nat.pair 0 (N+1)),?_,?_⟩
  · exact (Nat.le_succ N).trans ((Nat.right_le_pair _ _).trans (Nat.right_le_pair _ _))
  have he : ¬ event D e 0 0 (N+1) :=
    fun h => h.2 ⟨0,Nat.succ_pos _⟩ (fun i => i.elim0)
  simp [spike,Nat.unpair_pair,he]

theorem spike_no (h : ¬∀ i, ∃ j, ∀ k, D (e₀,i,j,k)) :
    ∃ c : ℝ, 0 < c ∧ ∃ᶠ l in atTop, (spike D e₀ l:ℝ) = c := by
  obtain ⟨i,hi⟩ := not_forall.mp h
  refine ⟨1/((i:ℝ)+1),by positivity,frequently_atTop.2 fun N => ?_⟩
  obtain ⟨s,hs⟩ := row_infinite hi N
  exact ⟨Nat.pair i (Nat.pair N s),(Nat.left_le_pair _ _).trans (Nat.right_le_pair _ _),
    by simp [spike,Nat.unpair_pair,hs]⟩

theorem signalseq {p : ℕ → Prop} (hp : pi03 p) :
    ∃ (F : ℕ → Program) (a : ℕ → ℕ → ℚ), Computable F ∧ ∀ e,
      computes (F e) (a e) ∧ unitSequence (a e) ∧
      (p e → targetInterval (a e) = {0}) ∧
      (¬p e → ∃ c > (0:ℝ), targetInterval (a e) = Set.Icc 0 c) := by
  obtain ⟨D,hd,he⟩ := primitive_matrix hp
  obtain ⟨F,hF,hc⟩ := program_family (a := spike D) (pr_spike hd).to_comp
  refine ⟨F,spike D,hF,fun e => ⟨hc e,spike_unit D e,?_,?_⟩⟩
  · intro h
    have ht := spike_yes ((he e).mp h)
    simp only [targetInterval,ht.liminf_eq,ht.limsup_eq,Set.Icc_self]
  intro h
  let v := fun n => (spike D e n:ℝ)
  have hl : ∀ᶠ n in atTop, 0 ≤ v n :=
    Eventually.of_forall fun n => by dsimp [v]; exact_mod_cast (spike_unit D e n).1
  have hu : ∀ᶠ n in atTop, v n ≤ 1 :=
    Eventually.of_forall fun n => by dsimp [v]; exact_mod_cast (spike_unit D e n).2
  have h1 := isBoundedUnder_of_eventually_le hu
  have h2 := isBoundedUnder_of_eventually_ge hl
  have hz : liminf v atTop = 0 :=
    le_antisymm (liminf_le_of_frequently_le ((spike_zero D e).mono fun _ h => h.le) h2)
      (le_liminf_of_le h1.isCoboundedUnder_ge hl)
  obtain ⟨c,hc,hf⟩ := spike_no (mt (he e).mpr h)
  exact ⟨limsup v atTop,hc.trans_le (le_limsup_of_frequently_le (hf.mono fun _ h => h.ge) h1),
    congrArg (fun x => Set.Icc x (limsup v atTop)) hz⟩

end Reduction
end Competing
