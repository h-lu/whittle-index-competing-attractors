module
public import Solutions.Timed.Warm

/-! Complete simulation, including interior times in each repetition. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Function
namespace Competing.Calendar.Machine
open Timer
namespace Timed

variable {u : Base} {n s i j a b k d : ℕ} {c v : Analog}

def Playing (u : Base) (x : Clock) := ∃ p : Play, x = showWord p ∧ p.1 = u

theorem playing_bit (hj : j < u.1) :
    Playing u (next^[j] (runBit u c n b k v)) := by
  unfold runBit
  rw [show u.1-1 = u.1-1-j+j by omega,
    show next^[j] _ = _ from hold_steps (u := u) (c := c) (n := n) (b := b) (k := k)
      (v := v) j (u.1-1-j)]
  exact ⟨_,rfl,rfl⟩

theorem playing_at (hi : i < u.1+2) (hj : j < u.1) (c n) :
    Playing u (next^[i*u.1+j] (first u c n)) := by
  cases i with
  | zero =>
    rw [zero_mul,zero_add]
    exact playing_bit (n := n) (c := c) (v := c) (b := 2) (k := u.1-1) hj
  | succ i =>
    cases i with
    | zero =>
      rw [zero_add,one_mul,(second_step (by omega : 0 < u.1) c n).later]
      exact playing_bit (n := n) (c := c) (v := c) (b := 1) (k := u.1-1) hj
    | succ i =>
      rw [show i+1+1 = 2+i by omega,(present_at (j := i) (by omega : i < u.1) c n).later]
      exact playing_bit (n := n) (c := c) (v := pop^[i] c) (b := 0) (k := u.1-1-i) hj

theorem div_split {M D : ℕ} (hp : 0 < D) (hk : k < M*D) :
    ∃ i j, i < M ∧ j < D ∧ k = i*D+j :=
  ⟨k/D,k%D,(Nat.div_lt_iff_lt_mul hp).mpr hk,Nat.mod_lt _ hp,
    by rw [mul_comm, Nat.div_add_mod]⟩

theorem lift_word (hu : 0 < u.1) (hk : k ≤ Timer.width u.1) (c n) :
    Path (first u c n) (k*factor u.1) (next^[k] (first u c n)) := by
  induction k with
  | zero => rw [zero_mul];exact Path.zero _
  | succ k ih =>
    obtain ⟨i,j,hi,hj,he⟩ := div_split (M := u.1+2) hu hk
    rw [Nat.succ_mul,iterate_succ_apply']
    apply (ih (by omega)).follow
    rw [he]
    obtain ⟨p,hp,rfl⟩ := playing_at hi hj c n
    rw [hp]
    exact (stretch p).1

def weight (s) := s*factor s
def period (s : ℕ) := (s+2)*weight s

theorem full (hu : 0 < u.1) (c n) :
    Path (first u c n) (period u.1) (after u c n) := by
  have h := lift_word hu (le_refl (Timer.width u.1)) c n
  rw [show next^[Timer.width u.1] _ = _ from complete hu c n] at h
  exact h.recast (by rw [period,weight,Timer.width,mul_assoc])

theorem read_word (hi : i < u.1+2) (hd : d < weight u.1) (c n) (hu : 0 < u.1) :
    observe (step^[i*weight u.1+d] (embed (first u c n))) = duplex (symbolAt c i) := by
  obtain ⟨j,k,hj,hk,rfl⟩ := div_split (M := u.1) (factor_pos u.1) hd
  have ht : i*u.1+j < Timer.width u.1 := by
    unfold Timer.width
    exact (Nat.add_lt_add_left hj _).trans_le (by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hi)
  rw [weight,← mul_assoc,← add_assoc,← add_mul,(lift_word hu ht.le c n).later,
    ← visible hi hj c n]
  obtain ⟨p,hp,he⟩ := playing_at hi hj c n
  rw [hp]
  exact (stretch p).2 k (he.symm ▸ hk)

end Timed
end Competing.Calendar.Machine
