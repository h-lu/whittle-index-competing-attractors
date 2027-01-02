module
public import Solutions.Calendar.Routing

/-! Index the full memory as 2,000 periods, with the sampled
activations at the first 1,000 last positions. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
namespace Competing.Calendar
variable {n : ℕ}

def split (n : ℕ) : Fin 2000 × Fin (period n) ≃ Step n :=
  finProdFinEquiv.trans (finCongr (memory_eq n).symm)

theorem split_ticks (a : Fin 2000) (b : Fin (period n)) :
    ticks (split n (a,b)) = a.val * period n + (b.val+1) := by
  change (finProdFinEquiv (m := 2000) (n := period n) (a,b)).val + 1 = _
  rw [finProdFinEquiv_apply_val]
  dsimp only
  ring

def lagAt (n : ℕ) (i : Fin 1000) : Step n :=
  split n (⟨i.val,by omega⟩,⟨period n - 1, by have := length_pos n;omega⟩)

theorem lagAt_ticks (n : ℕ) (i) : ticks (lagAt n i) = (i.val+1)*period n := by
  rw [lagAt,split_ticks,add_mul,one_mul]
  have := length_pos n
  simp only
  omega

theorem lagAt_inj (n) : Function.Injective (lagAt n) :=
  fun _ _ h => Fin.ext (congrArg (fun p => p.1.val) ((split n).injective h))

def samples (n) := univ.image (lagAt n)

@[simp] theorem sample_count (n) : (samples n).card = 1000 := by
  rw [samples,card_image_of_injective _ (lagAt_inj n),card_univ,Fintype.card_fin]

theorem sampled {k : Step n} (hk : k ∈ samples n) : period n ∣ ticks k := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp hk
  rw [lagAt_ticks]
  exact dvd_mul_left _ _

theorem sample_iff {k : Step n} :
    k ∈ samples n ↔ period n ∣ ticks k ∧ ticks k ≤ 1000*period n := by
  constructor
  · intro hk
    refine ⟨sampled hk,?_⟩
    obtain ⟨i,_,rfl⟩ := mem_image.mp hk
    rw [lagAt_ticks]
    exact Nat.mul_le_mul_right _ i.isLt
  rintro ⟨⟨i,hi⟩,hl⟩
  rw [hi,mul_comm] at hl
  have hb := Nat.le_of_mul_le_mul_right hl (length_pos n)
  have hp := (ticks_range k).1
  rcases i with _|i
  · simp [hi] at hp
  refine mem_image.mpr ⟨⟨i,hb⟩,mem_univ _,ticks_inj _ ?_⟩
  rw [hi,lagAt_ticks,mul_comm]

def copy (n s : ℕ) (hs : s < period n) (hs' : 0 < s) (a : Fin 2000) :=
  split n (a,⟨s-1,by omega⟩)

theorem copy_ticks (n s) (hs hp) (i) :
    ticks (copy n s hs hp i) = i.val*period n + s := by
  rw [copy,split_ticks];simp [Nat.sub_add_cancel hp]

theorem copy_inj (n s) (hs hp) : Function.Injective (copy n s hs hp) :=
  fun _ _ h => congrArg Prod.fst ((split n).injective h)

def residue (k : Step n) := ticks k % period n

theorem copied (n s) (hs hp) (a) : residue (copy n s hs hp a) = s := by
  rw [residue,copy_ticks,add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hs]

theorem copies (n s : ℕ) (hs : s < period n) (hp : 0 < s) :
    (univ.filter fun k : Step n => residue k = s) = univ.image (copy n s hs hp) := by
  ext k
  simp only [mem_filter,mem_univ,true_and,mem_image]
  constructor
  · intro hk
    let a := ticks k / period n
    have hq : a*period n+s = ticks k := by
      unfold a
      rw [show s = ticks k % period n from hk.symm,mul_comm,add_comm,Nat.mod_add_div]
    have hb : a < 2000 := by
      by_contra! ha
      have he := Nat.mul_le_mul_right (period n) ha
      linarith [(ticks_range k).2]
    exact ⟨⟨a,hb⟩,ticks_inj _ ((copy_ticks ..).trans hq)⟩
  rintro ⟨a,rfl⟩
  exact copied ..

theorem residue_count (n s) (hs : s < period n) (hp : 0 < s) :
    (univ.filter fun k : Step n => residue k = s).card = 2000 := by
  rw [copies n s hs hp,card_image_of_injective _ (copy_inj ..),card_univ,Fintype.card_fin]

theorem sum_copies {M : Type*} [AddCommMonoid M] (f : Step n → M)
    {s} (hs : s < period n) (hp : 0 < s) :
    ∑ k ∈ univ.filter (fun k : Step n => residue k = s), f k =
      ∑ i, f (copy n s hs hp i) := by
  rw [copies n s hs hp,sum_image (copy_inj ..).injOn]

end Competing.Calendar
