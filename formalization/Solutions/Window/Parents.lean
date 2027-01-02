module
public import Solutions.Calendar.Bounds

/-! Backward propagation over a finite interval. If a positive
sample is bounded above by a previous sample plus a constant, one
can find a large ancestor on demand. With strictly negative drift
the same argument gives a uniform finite extinction bound. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
namespace Competing.Calendar
variable {n t u r s a b m : ℕ} {v : ℕ → ℝ} {d : ℝ}

def span (n : ℕ) := 2000 * period n
def blockLen (n : ℕ) := 1000 * period n
theorem span_pos (n) : 0 < span n := by have := length_pos n;unfold span;omega
theorem block_pos (n) : 0 < blockLen n := by have := length_pos n;unfold blockLen;omega
theorem twice (n) : span n = 2 * blockLen n := by unfold span blockLen;ring
theorem span_eq (n) : span n = memory n + 1 := (memory_eq n).symm

structure Parent (n t u : ℕ) : Prop where
  lt : u < t
  near : t ≤ u + blockLen n
  same : u ≡ t [MOD period n]

theorem Parent.near' (h : Parent n t u) : t ≤ u + span n := by
  have := h.near; rw [twice];omega

def back (t : ℕ) (k : Step n) := t - ticks k

theorem back_bounds (t : ℕ) (k : Step n) (ht : span n ≤ t) :
    t-span n ≤ back t k ∧ back t k < t ∧ back t k + ticks k = t := by
  have hh := ticks_range k
  unfold span at *
  unfold back;omega

theorem back_parent (ht : span n ≤ t) {k : Step n} (hk : k ∈ samples n) :
    Parent n t (back t k) := by
  have hh := back_bounds t k ht
  have hv : ticks k ≤ blockLen n := (sample_iff.mp hk).2
  refine ⟨hh.2.1,by omega,?_⟩
  apply Nat.ModEq.symm
  exact (Nat.modEq_iff_dvd' hh.2.1.le).mpr (by rw [show t-back t k = ticks k by omega]; exact sampled hk) |>.symm

theorem parent_step (h : Parent n t u) :
    ∃ k ∈ samples n, back t k = u := by
  have hh := h.near
  have hl := h.lt
  have he : t-u ≤ memory n + 1 := by rw [← span_eq,twice];omega
  let k : Step n := ⟨t-u-1,by omega⟩
  have hk : ticks k = t-u := by unfold ticks k; simp;omega
  exact ⟨k,sample_iff.mpr (by rw [hk];exact ⟨(Nat.modEq_iff_dvd' hl.le).mp h.same,by
    change t-u ≤ blockLen n;omega⟩),by rw [back,hk];omega⟩

def mean (n : ℕ) (v : ℕ → ℝ) (t : ℕ) :=
  (∑ k ∈ samples n, v (back t k))/1000

theorem mean_le (ht : span n ≤ t) {x : ℝ} (hv : ∀ u, Parent n t u → v u ≤ x) :
    mean n v t ≤ x := by
  have h := sum_le_sum fun k hk => hv _ (back_parent ht hk)
  rw [sum_const,nsmul_eq_mul,sample_count] at h
  unfold mean;push_cast at h;linarith

theorem le_mean (ht : span n ≤ t) {x : ℝ} (hv : ∀ u, Parent n t u → x ≤ v u) :
    x ≤ mean n v t := by
  have h := sum_le_sum fun k hk => hv _ (back_parent ht hk)
  rw [sum_const,nsmul_eq_mul,sample_count] at h
  unfold mean;push_cast at h;linarith

theorem mean_max (ht : span n ≤ t) (v : ℕ → ℝ) :
    ∃ u, Parent n t u ∧ mean n v t ≤ v u := by
  obtain ⟨k,hk,he⟩ := exists_max_image (samples n) (fun k => v (back t k))
    (card_pos.mp (by rw [sample_count];decide))
  refine ⟨_,back_parent ht hk,mean_le ht fun u hu => ?_⟩
  obtain ⟨j,hj,rfl⟩ := parent_step hu
  exact he j hj

theorem mean_unit (ht : span n ≤ t) (hv : ∀ s, Parent n t s → v s ∈ Set.Icc (0:ℝ) 1) :
    mean n v t ∈ Set.Icc (0:ℝ) 1 :=
  ⟨le_mean ht fun s h => (hv s h).1,mean_le ht fun s h => (hv s h).2⟩

theorem ancestor (h : a ≤ t) (hd : 0 ≤ d) (hx : d * ((t-a:ℕ):ℝ) < v t)
    (hp : ∀ s, a < s → s ≤ t → s ≡ t [MOD period n] → 0 < v s →
      ∃ r, Parent n s r ∧ v s ≤ v r + d) :
    ∃ u, u ≤ a ∧ a ≤ u + blockLen n ∧ u ≡ t [MOD period n] ∧
      v t - d * ((t-a:ℕ):ℝ) ≤ v u := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    rcases h.eq_or_lt with rfl|hlt
    · exact ⟨_,le_rfl,Nat.le_add_right ..,Nat.ModEq.rfl,by simp⟩
    obtain ⟨s,hs,he⟩ := hp t hlt le_rfl Nat.ModEq.rfl (lt_of_le_of_lt (by positivity) hx)
    have hl := hs.lt
    have he1 : d ≤ d * ((t-a:ℕ):ℝ) := le_mul_of_one_le_right hd (by exact_mod_cast
      (show 1 ≤ t-a by omega))
    by_cases ha : s ≤ a
    · exact ⟨s,ha,h.trans hs.near,hs.same,by linarith⟩
    have hdif : ((s-a:ℕ):ℝ) + 1 ≤ ((t-a:ℕ):ℝ) := by exact_mod_cast (show s-a+1 ≤ t-a by omega)
    have hv := mul_le_mul_of_nonneg_left hdif hd
    obtain ⟨u,h1,h2,h3,h4⟩ := ih s hl (by omega) (by linarith)
      fun r hr hr' hs' => hp r hr (hr'.trans hl.le) (hs'.trans hs.same)
    exact ⟨u,h1,h2,h3.trans hs.same,by linarith⟩

theorem extinct (hd : 0 < d) (hm : 1 < (m:ℝ)*d)
    (h : a + m * blockLen n ≤ t)
    (hv : ∀ s, a ≤ s → s ≤ t → v s ≤ 1)
    (hp : ∀ s, a ≤ s → s ≤ t → s ≡ t [MOD period n] → 0 < v s →
      ∃ r, Parent n s r ∧ v s + d ≤ v r) : v t ≤ 0 := by
  by_contra! ht
  have hi (k : ℕ) (hk : k ≤ m) :
      ∃ s, a + (m-k) * blockLen n ≤ s ∧ s ≤ t ∧ s ≡ t [MOD period n] ∧
        v t + k*d ≤ v s := by
    induction k with
    | zero => exact ⟨t,by simpa,le_rfl,Nat.ModEq.rfl,by simp⟩
    | succ k ih =>
      obtain ⟨s,h1,h2,h3,h4⟩ := ih (by omega)
      obtain ⟨r,hr,he⟩ := hp s (by omega) h2 h3 (lt_of_lt_of_le (by positivity) h4)
      have := hr.near
      rw [show m-k = m-(k+1)+1 by omega,add_mul,one_mul] at h1
      refine ⟨r,by omega,hr.lt.le.trans h2,hr.same.trans h3,?_⟩
      push_cast;linarith
  obtain ⟨s,h1,h2,_,h4⟩ := hi m le_rfl
  linarith [hv s (by omega) h2]

end Competing.Calendar
