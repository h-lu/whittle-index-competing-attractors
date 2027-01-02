module
public import Solutions.Compiler.Config

/-! The assembled block implements every derived finite execution in
any larger deterministic table containing its rows. -/
@[expose] public section
set_option autoImplicit false
namespace Competing.Tape.Block

theorem subL {a b c : Table} (h : a ++ b ⊆ c) : a ⊆ c :=
  List.Subset.trans (List.subset_append_left _ _) h
theorem subR {a b c : Table} (h : a ++ b ⊆ c) : b ⊆ c :=
  List.Subset.trans (List.subset_append_right _ _) h

variable {t : Table} {p : Code} {x y : Memory} {i j s e : ℕ} {w u : Bits} {a : Config}

theorem Does.execute (h : Does p x i y j w) (hk : t.Pairwise separate)
    (ht : make p s e ⊆ t) (ha : Fits a s x i u) :
    ∃ b, Reach t a b ∧ Fits b e y j (u ++ w) := by
  induction h generalizing s e a u with
  | idle =>
    rw [make] at ht
    refine ⟨_,Reach.one _ _,?_⟩
    rw [use_page hk ht ha]
    exact ha.stay _ _
  | out =>
    rw [make] at ht
    refine ⟨_,Reach.one _ _,?_⟩
    rw [List.append_nil,use_page hk ht ha]
    exact ha.out _
  | back =>
    rw [make] at ht
    refine ⟨_,Reach.one _ _,?_⟩
    rw [List.append_nil,use_page hk ht ha]
    exact ha.back _
  | put =>
    rw [make] at ht
    refine ⟨_,Reach.one _ _,?_⟩
    rw [List.append_nil,use_page hk ht ha]
    exact ha.put _ _
  | emit x i b =>
    rw [make] at ht
    refine ⟨_,Reach.one _ _,?_⟩
    rw [use_page hk ht ha]
    cases b
    · exact ha.stay (fun _ => e) 1
    · exact ha.stay (fun _ => e) 2
  | seq _ _ hp hq =>
    rw [make] at ht
    obtain ⟨b,hb,fb⟩ := hp (subL ht) ha
    obtain ⟨c,hc,fc⟩ := hq (subR ht) fb
    exact ⟨c,hb.trans hc,by rw [← List.append_assoc]; exact fc⟩
  | yes hy _ hp =>
    rw [make] at ht
    have he := ha.jump hk (subL ht)
    rw [ite_eq_left hy] at he
    obtain ⟨b,hb,fb⟩ := hp (subL (subR ht)) he
    exact ⟨b,(Reach.one _ _).trans hb,fb⟩
  | no hn _ hp =>
    rw [make] at ht
    have he := ha.jump hk (subL ht)
    rw [hn,ite_eq_right (by decide : ¬false = true)] at he
    obtain ⟨b,hb,fb⟩ := hp (subR (subR ht)) he
    exact ⟨b,(Reach.one _ _).trans hb,fb⟩
  | stop hn =>
    rw [make] at ht
    have he := ha.jump hk (subL ht)
    rw [hn,ite_eq_right (by decide : ¬false = true)] at he
    exact ⟨_,Reach.one _ _,by rw [List.append_nil]; exact he⟩
  | more hy _ _ hp hq =>
    have ht' := ht
    rw [make] at ht'
    have he := ha.jump hk (subL ht')
    rw [ite_eq_left hy] at he
    obtain ⟨b,hb,fb⟩ := hp (subR ht') he
    obtain ⟨c,hc,fc⟩ := hq ht fb
    exact ⟨c,(Reach.one _ _).trans (hb.trans hc),by rw [← List.append_assoc]; exact fc⟩

def entry (e : ℕ) := page 0 (fun _ => 3) 1 (fun _ => e) 0
def zeros : Counter.Store := fun _ => 0

theorem init (m n : ℕ) (hk : t.Pairwise separate) (ht : entry e ⊆ t) :
    Fits (step t (start n)) e (mem m zeros) 0 [] := by
  have hscan : (start n).right.headD 0 < 4 := by
    unfold start
    dsimp only
    cases bits n with
    | nil => decide
    | cons b w => cases b <;> simp
  let x : Memory := fun i => if i = 0 then ⟨_,hscan⟩ else 0
  have hx : Fits (start n) 0 x 0 [] := by
    refine ⟨rfl,?_,?_,rfl⟩
    · intro k; simp [start,List.getD,x]
    intro k hk
    obtain rfl : k = 0 := by omega
    exact (head_d _).symm
  have he : Function.update x 0 3 = mem m zeros := by
    funext i
    cases i with
    | zero => simp [mem]
    | succ i => simp [mem,zeros,x]
  rw [use_page hk ht hx,← he]
  exact hx.put _ _

end Competing.Tape.Block
