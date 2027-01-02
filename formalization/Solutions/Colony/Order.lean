module
public import Solutions.Chance.Strict
public import Solutions.Memory.Step
public import Solutions.Reuse.Priority

/-! Rank by state and then label. Each altered column contributes at most
one to the rank of any unaltered label. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing

open Memory Memory.Node
namespace Colony
variable {m p N K L t u : ℕ}

variable {I Y : Type} [LinearOrder Y] {f : I → Y} {s : Finset I}

def before (f : I → Y) (s : Finset I) (i : I) :=
  #{j ∈ s | f j < f i}

theorem before_lt {i : I} (hi : i ∈ s) (f : I → Y) : before f s i < s.card :=
  card_lt_card ⟨filter_subset ..,fun h => (lt_irrefl _) (mem_filter.mp (h hi)).2⟩

theorem earlier {i j : I} (hi : i ∈ s) (hj : f i < f j) :
    before f s i < before f s j :=
  card_lt_card ⟨fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.trans hj⟩,
    fun h => (lt_irrefl _) (mem_filter.mp (h (mem_filter.mpr ⟨hi,hj⟩))).2⟩

theorem first (hf : Injective f) (s : Finset I) (K) :
    #{i ∈ s | before f s i < K} = min s.card K := by
  let g : s → Fin s.card := fun i => ⟨before f s i, before_lt i.property f⟩
  have hi : Injective g := by
    intro i j he
    have hv := congrArg Fin.val he
    rcases lt_trichotomy (f i) (f j) with hl|hl|hl
    · exact ((earlier i.property hl).ne hv).elim
    · exact Subtype.ext (hf hl)
    exact ((earlier j.property hl).ne hv.symm).elim
  have hr := Fintype.bijective_iff_injective_and_card g |>.mpr ⟨hi,by simp⟩
  let d := min s.card K
  apply Eq.trans _ (card_range d)
  refine card_bij (fun i _ => before f s i) (fun i h => ?_)
    (fun i h j h' he => congrArg Subtype.val (hi (a₁ := ⟨i,(mem_filter.mp h).1⟩)
      (a₂ := ⟨j,(mem_filter.mp h').1⟩) (Fin.ext he))) ?_
  · exact mem_range.mpr (lt_min (before_lt (mem_filter.mp h).1 f) (mem_filter.mp h).2)
  intro k hk
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp (mem_range.mp hk)
  obtain ⟨i,hi⟩ := hr.2 ⟨k,h₁⟩
  have he : before f s i = k := congrArg Fin.val hi
  exact ⟨i,mem_filter.mpr ⟨i.property,he.trans_lt h₂⟩,he⟩

theorem changed {r s a : Finset I} (h : ∀ i ∉ a, i ∈ r → i ∈ s) :
    r.card ≤ s.card + a.card :=
  (card_le_card (show r ⊆ s ∪ a from fun i hi => mem_union.mpr <|
    or_iff_not_imp_right.mpr fun ha => h i ha hi)).trans (card_union_le ..)

abbrev Row (m p N : ℕ) := Fin N → Node m p

def label (x : Row m p N) (i : Fin N) := toLex (num (x i),i)
def place (x : Row m p N) := before (label x) univ
def take (K : ℕ) (x : Row m p N) (i) := decide (place x i < K)

theorem inj (x : Row m p N) : Injective (label x) := fun _ _ h =>
  congrArg (fun a => (ofLex a).2) h

theorem take_card (x : Row m p N) (K) :
    #{i | take K x i} = min N K := by
  rw [show univ.filter (fun i => take K x i = true) = univ.filter (fun i => before (label x) univ i < K) by ext;rw [mem_filter,mem_filter];exact and_congr Iff.rfl decide_eq_true_iff]
  simpa using first (inj x) univ K

theorem prior {x : Row m p N} {i j} (h : num (x i) < num (x j)) :
    place x i < place x j := earlier (mem_univ _) (Prod.Lex.lt_iff.mpr (Or.inl h) : label x i < label x j)

def move (b : Budget) (x : Row m p b.N) : Move b :=
  ⟨_,(take_card x b.K).trans (min_eq_right b.lt.le)⟩

theorem act_move (b : Budget) (x : Row m p b.N) (i) :
    act (move b x) i = take b.K x i := by simp [act,move]

theorem quotas (b : Budget) (x : Row m p b.N) :
    activeCounts (num ∘ x) (move b x) = wCounts b (counts (num ∘ x)) := by
  apply active_eq_of_order Fin.val Fin.val_injective
  intro i hi j hj
  by_contra! ho
  exact hj (mem_filter.mpr ⟨mem_univ _,decide_eq_true
    (lt_trans (prior (x := x) ho) (of_decide_eq_true (mem_filter.mp hi).2))⟩)

end Colony
end Competing
