module
public import Solutions.Queue.Binary
public import Mathlib.Analysis.PSeries

/-! Each permanently visible target is eventually served, regardless
of the delay before it was printed. -/
@[expose] public section
set_option autoImplicit false
open Filter Topology Finset
namespace Competing.Tape

def rate (n : ℕ) : ℚ := 1/((n:ℚ)+1)
def clip (x v d : ℚ) := max (x-d) (min v (x+d))

theorem rate_pos (n : ℕ) : 0 < rate n := by unfold rate; positivity

theorem clip_between (x v : ℚ) {d : ℚ} (hd : 0 < d) :
    clip x v d ∈ Set.Icc (min x v) (max x v) ∧ |clip x v d - x| ≤ d := by
  unfold clip
  rw [Set.mem_Icc,abs_le]
  constructor
  · exact ⟨le_max_of_le_right (le_min (min_le_right _ _)
      ((min_le_left _ _).trans (by linarith))),
      max_le ((show x - d ≤ x by linarith).trans (le_max_left _ _))
        ((min_le_left _ _).trans (le_max_right _ _))⟩
  constructor
  · linarith [le_max_left (x-d) (min v (x+d))]
  · have he : max (x-d) (min v (x+d)) ≤ x+d :=
      max_le (by linarith) (min_le_right _ _)
    linarith

theorem clip_distance (x v : ℚ) {d : ℚ} (hd : 0 < d) (h : clip x v d ≠ v) :
    |clip x v d - v| + d = |x-v| := by
  unfold clip at *
  rcases lt_or_ge v (x-d) with hv|hv
  · rw [max_eq_left ((min_le_left _ _).trans hv.le),
      abs_of_pos (by linarith),abs_of_pos (by linarith)]
    ring
  rcases lt_or_ge (x+d) v with hw|hw
  · rw [min_eq_right hw.le,max_eq_right (by linarith),
      abs_of_neg (by linarith),abs_of_neg (by linarith)]
    ring
  exact (h (by rw [min_eq_left hw,max_eq_right hv])).elim

theorem queue_eq (e s : ℕ) :
    queue e (s+1) = match (complete e (s+1))[(queue e s).2]? with
      | none => queue e s
      | some v =>
        let y := clip (queue e s).1 v (rate s)
        (y, if y = v then (queue e s).2 + 1 else (queue e s).2) := by
  simp only [queue,serve,Nat.cast_add,Nat.cast_one]
  split <;> rename_i hc <;> rw [hc]; rfl

theorem queue_move (e s : ℕ) :
    (queue e s).2 ≤ (queue e (s+1)).2 ∧
    (queue e (s+1)).2 ≤ (queue e s).2 + 1 ∧
    |(queue e (s+1)).1 - (queue e s).1| ≤ rate s ∧
    (queue e (s+1)).1 ∈ Set.Icc (0:ℚ) 1 := by
  induction s with
  | zero =>
    rw [queue_eq]
    split
    · simp [queue, (rate_pos 0).le]
    · rename_i v hv
      obtain ⟨h1,h2⟩ := clip_between (queue e 0).1 v (rate_pos 0)
      obtain ⟨h3,h4⟩ := complete_bound hv
      exact ⟨by dsimp; split <;> omega, by dsimp; split <;> omega, h2,
        (le_min (by simp [queue]) h3).trans h1.1,h1.2.trans (max_le (by simp [queue]) h4)⟩
  | succ s ih =>
    rw [queue_eq e (s+1)]
    split
    · exact ⟨le_rfl,Nat.le_succ _, by simpa using (rate_pos (s+1)).le,ih.2.2.2⟩
    · rename_i v hv
      obtain ⟨h1,h2⟩ := clip_between (queue e (s+1)).1 v (rate_pos (s+1))
      obtain ⟨h3,h4⟩ := complete_bound hv
      exact ⟨by dsimp; split <;> omega, by dsimp; split <;> omega, h2,
        (le_min ih.2.2.2.1 h3).trans h1.1,h1.2.trans (max_le ih.2.2.2.2 h4)⟩

theorem queue_mono (e : ℕ) : Monotone (fun s => (queue e s).2) :=
  monotone_nat_of_le_succ (fun s => (queue_move e s).1)

theorem queue_count (e s : ℕ) : (queue e s).2 ≤ s := by
  induction s with
  | zero => exact le_rfl
  | succ s ih => exact (queue_move e s).2.1.trans (Nat.succ_le_succ ih)

theorem h_bounds (e : ℕ) : unitSequence (h e) ∧
    ∀ s, |h e (s+1) - h e s| ≤ rate s := by
  unfold h
  by_cases he : e = 0
  · simp [he,unitSequence,fun n => (rate_pos n).le]
  simp only [he,ite_false]
  refine ⟨fun n => ?_, fun s => (queue_move e s).2.2.1⟩
  cases n with
  | zero => simp [queue]
  | succ n => exact (queue_move e n).2.2.2

variable {e : ℕ} {a : ℕ → ℚ}

theorem target_eq (ha : Candidate.emits e a) {j s : ℕ} {q : ℚ}
    (h : (complete e s)[j]? = some q) : q = a j := by
  obtain ⟨t,ht,he⟩ := ((eventually_ge_atTop s).and (ha j)).exists
  exact Option.some.inj ((complete_keep ht h).symm.trans he)

theorem queue_advance (ha : Candidate.emits e a) (s : ℕ)
    (h : (queue e s).2 < (queue e (s+1)).2) :
    (queue e (s+1)).1 = a (queue e s).2 := by
  rw [queue_eq] at h ⊢
  split at h
  · exact (lt_irrefl _ h).elim
  · rename_i v hv
    change _ < if _ then _ else _ at h
    split at h
    · rename_i hc
      exact hc.trans (target_eq ha hv)
    · exact (lt_irrefl _ h).elim

theorem no_stall (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n)
    (hd : ∀ᶠ n in atTop, f (n+1) + 1/((n:ℝ)+1) = f n) : False := by
  let S := fun n => ∑ i ∈ range n, 1/((i:ℝ)+1)
  obtain ⟨k,hk⟩ := eventually_atTop.1 hd
  have h : ∀ n ≥ k, f n + S n = f k + S k := by
    intro n hn
    induction n,hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      rw [show S (n+1) = S n + 1/((n:ℝ)+1) from sum_range_succ _ n]
      linarith [hk n hn]
  obtain ⟨n,hn,h'⟩ := ((eventually_ge_atTop k).and
    (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually
      (eventually_gt_atTop (f k + S k)))).exists
  change f k + S k < S n at h'
  linarith [h n hn,hf n]

theorem queue_progress (ha : Candidate.emits e a) (s : ℕ) :
    ∃ t, (queue e s).2 < (queue e (t+1)).2 := by
  by_contra! hn
  let j := (queue e s).2
  refine no_stall (fun n => |((queue e n).1:ℝ) - (a j : ℝ)|) (fun _ => abs_nonneg _) ?_
  have hp := (tendsto_add_atTop_nat 1).eventually (ha j)
  filter_upwards [eventually_ge_atTop s,hp] with n hs ha'
  have h1 : (queue e n).2 = j :=
    le_antisymm ((queue_move e n).1.trans (hn n)) (queue_mono e hs)
  have h2 := hn n
  rw [queue_eq,h1,ha'] at h2 ⊢
  change (if _ then j+1 else j) ≤ j at h2
  have hne : clip (queue e n).1 (a j) (rate n) ≠ a j := by
    intro he
    rw [ite_eq_left he] at h2
    omega
  have H := congrArg (fun v : ℚ => (v:ℝ)) (clip_distance _ _ (rate_pos n) hne)
  simpa [rate] using H

theorem queue_tendsto (ha : Candidate.emits e a) :
    Tendsto (fun s => (queue e s).2) atTop atTop := by
  refine tendsto_atTop.2 fun j => ?_
  induction j with
  | zero => exact Eventually.of_forall fun _ => Nat.zero_le _
  | succ j ih =>
    obtain ⟨s,hs⟩ := ih.exists
    obtain ⟨t,ht⟩ := queue_progress ha s
    exact (eventually_ge_atTop (t+1)).mono fun n hn =>
      (Nat.succ_le_of_lt (hs.trans_lt ht)).trans (queue_mono e hn)

theorem queue_reaches (ha : Candidate.emits e a) (j : ℕ) :
    ∃ n, j+1 ≤ n ∧ (queue e n).2 = j+1 ∧ (queue e n).1 = a j := by
  have hx : ∃ n, j < (queue e n).2 :=
    ((queue_tendsto ha).eventually (eventually_gt_atTop j)).exists
  let n := Nat.find hx
  have hn : j < (queue e n).2 := Nat.find_spec hx
  have hmin : ∀ k < n, ¬j < (queue e k).2 := fun _ hk => Nat.find_min hx hk
  refine ⟨n,hn.trans_le (queue_count e n),?_⟩
  clear_value n
  cases n with
  | zero => simp [queue] at hn
  | succ n =>
    have h1 : (queue e n).2 ≤ j := le_of_not_gt (hmin n n.lt_succ_self)
    have h2 := (queue_move e n).2.1
    have he : (queue e n).2 = j := by omega
    exact ⟨by omega, (queue_advance ha n (by omega)).trans (congrArg a he)⟩

theorem queue_tail (ha : Candidate.emits e a) (he : 0 < e)
    (P : ℝ → Prop) (hp : ∀ x y z : ℝ, P x → P y → min x y ≤ z → z ≤ max x y → P z) :
    (∀ᶠ n in atTop, P (h e n)) ↔ ∀ᶠ n in atTop, P (a n) := by
  simp only [h, he.ne',ite_false]
  constructor
  · intro hw
    obtain ⟨k,hk⟩ := eventually_atTop.1 hw
    filter_upwards [eventually_ge_atTop k] with j hj
    obtain ⟨n,hn,_,heq⟩ := queue_reaches ha j
    rw [← heq]
    exact hk n (by omega)
  intro hw
  obtain ⟨j,hj⟩ := eventually_atTop.1 hw
  obtain ⟨n,_,hn,heq⟩ := queue_reaches ha j
  filter_upwards [eventually_ge_atTop n] with s hs
  induction s,hs using Nat.le_induction with
  | base => rw [heq]; exact hj j le_rfl
  | succ s hs ih =>
    rw [queue_eq]
    split
    · exact ih
    · rename_i v hv
      have hv' : P v := by
        rw [target_eq ha hv]
        exact hj _ (le_trans (by omega : j ≤ (queue e n).2) (queue_mono e hs))
      have hu := (clip_between (queue e s).1 v (rate_pos s)).1
      exact hp _ _ _ ih hv' (by exact_mod_cast hu.1) (by exact_mod_cast hu.2)

theorem queue_interval (ha : Candidate.emits e a) (he : 0 < e) :
    targetInterval (h e) = targetInterval a := by
  let v := fun n => (h e n:ℝ)
  let w := fun n => (a n:ℝ)
  have hlo : liminf v atTop = liminf w atTop := by
    unfold liminf limsInf
    congr 1
    ext x
    simp only [Set.mem_ofPred_eq,eventually_map]
    exact queue_tail ha he (x ≤ ·) (fun _ _ _ h1 h2 h3 _ => (le_min h1 h2).trans h3)
  have hhi : limsup v atTop = limsup w atTop := by
    unfold limsup limsSup
    congr 1
    ext x
    simp only [Set.mem_ofPred_eq,eventually_map]
    exact queue_tail ha he (· ≤ x) (fun _ _ _ h1 h2 _ h3 => h3.trans (max_le h1 h2))
  exact congrArg₂ Set.Icc hlo hhi

end Competing.Tape
