module
public import Solutions.Birth.Laws

/-! One finite uniform draw realizes an entire family of rational
thresholds. Reversing the finite partition implements exact reflection
when two thresholds add to one. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace Competing.Memory.Birth
open Mass
variable {I : Type} [Fintype I] {n : ℕ} {a b : ℚ}

def bins (f : I → ℚ) := ∏ i, (f i).den

theorem bins_pos (f : I → ℚ) : 0 < bins f := prod_pos fun _ _ => Rat.den_pos _

theorem bins_dvd (f : I → ℚ) (i) : (f i).den ∣ bins f :=
  dvd_prod_of_mem (fun i => (f i).den) (mem_univ i)

def exactAt (n : ℕ) (a : ℚ) := ∃ l : ℕ, l ≤ n ∧ (l:ℚ) = n*a

theorem aligned (ha : a ∈ Set.Icc (0:ℚ) 1) (hn : a.den ∣ n) : exactAt n a := by
  have ht : ((a.num.toNat * (n / a.den) : ℕ) : ℚ) = n * a := by
    rw [Nat.cast_mul,Nat.cast_div_charZero hn,← Int.cast_natCast,
      Int.toNat_of_nonneg (Rat.num_nonneg.mpr ha.1)]
    calc
      _ = n * ((a.num:ℚ) / a.den) := by ring
      _ = _ := by rw [Rat.num_div_den]
  refine ⟨_,?_,ht⟩
  exact_mod_cast ht.trans_le (mul_le_of_le_one_right (Nat.cast_nonneg _) ha.2)

def hit (a : ℚ) (z : Fin n) := decide ((z.val:ℚ) < n*a)
def bitQ (b : Bool) : ℚ := if b then 1 else 0

@[simp] theorem hit_iff (z : Fin n) : hit a z = true ↔ (z.val:ℚ) < n*a := by simp [hit]

theorem hit_mono (h : a ≤ b) (z : Fin n) (ha : hit a z = true) : hit b z = true :=
  hit_iff z |>.mpr ((hit_iff z |>.mp ha).trans_le
    (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)))

theorem hit_reflect (ha : exactAt n a) (hab : a + b = 1) (z : Fin n) :
    hit b z.rev = !(hit a z) := by
  obtain ⟨l,hl,he⟩ := ha
  have hu : (n:ℚ) * b = ((n-l:ℕ):ℚ) := by
    rw [Nat.cast_sub hl,he,show b = 1-a by linarith];ring
  apply Bool.eq_iff_iff.mpr
  rw [Bool.not_eq_true',← Bool.not_eq_true,hit_iff,hit_iff,← he,hu,
    Nat.cast_lt,Nat.cast_lt,Fin.val_rev]
  omega

theorem hit_prob (hn : 0 < n) (ha : exactAt n a) :
    flat (Fin n) (fun z => bitQ (hit a z)) = a := by
  obtain ⟨l,hl,he⟩ := ha
  have hx (z : Fin n) : hit a z = true ↔ z.val < l := by rw [hit_iff,← he,Nat.cast_lt]
  have hc : (univ.filter (fun z : Fin n => z.val < l)).card = l := by
    conv_rhs => rw [← card_range l]
    refine card_bij (fun z _ => z.val) (fun _ h => ?_) (fun _ _ _ _ h => Fin.ext h) ?_
    · simpa using h
    intro z hz
    have h := mem_range.mp hz
    exact ⟨⟨z,h.trans_le hl⟩,by simpa using h,rfl⟩
  rw [flat_eval,Fintype.card_fin]
  simp only [bitQ,hx,← sum_filter,sum_const,nsmul_eq_mul,mul_one,hc,he]
  exact mul_div_cancel_left₀ _ (Nat.cast_pos.mpr hn).ne'

theorem uniform_prob (hn : 0 < n) : prob (flat (Fin n)) := by
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  exact flat_prob _

theorem mean (f : I → ℚ) (i) (h : f i ∈ Set.Icc (0:ℚ) 1) :
    flat (Fin (bins f)) (fun z => bitQ (hit (f i) z)) = f i :=
  hit_prob (bins_pos _) (aligned h (bins_dvd _ _))

end Competing.Memory.Birth
