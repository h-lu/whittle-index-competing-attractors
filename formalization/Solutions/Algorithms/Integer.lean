module
public import Competing.Data

/-! Primitive recursive arithmetic with the actual Mathlib integer encoding.
No computability instance for rational arithmetic is assumed. -/
@[expose] public section
set_option autoImplicit false
open Encodable
namespace Competing.Alg

@[simp] theorem enc_pos (n : ℕ) : encode (n : ℤ) = 2*n := rfl
@[simp] theorem enc_neg (n : ℕ) : encode (Int.negSucc n) = 2*n+1 := rfl

theorem nat_dvd : PrimrecRel ((· ∣ ·) : ℕ → ℕ → Prop) := by
  unfold PrimrecRel
  exact (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.snd Primrec.fst)
    (Primrec.const 0)).of_eq fun _ => Nat.dvd_iff_mod_eq_zero.symm

theorem gcd : Primrec₂ Nat.gcd := by
  let p (x : ℕ × ℕ) (n : ℕ) := n ∣ x.1 ∧ n ∣ x.2
  have hp : PrimrecRel p :=
    (nat_dvd.comp Primrec.snd (Primrec.fst.comp Primrec.fst)).and
      (nat_dvd.comp Primrec.snd (Primrec.snd.comp Primrec.fst))
  apply Primrec₂.mk
  refine (Primrec.nat_findGreatest (Primrec.nat_add.comp Primrec.fst Primrec.snd) hp).of_eq ?_
  rintro ⟨a,b⟩
  apply Nat.findGreatest_eq_iff.mpr
  have h : a.gcd b ≤ a+b := by
    by_cases ha : a = 0
    · simp [ha]
    · exact (Nat.le_of_dvd (Nat.pos_of_ne_zero ha) (Nat.gcd_dvd_left ..)).trans (Nat.le_add_right ..)
  refine ⟨h,fun _ => ⟨Nat.gcd_dvd_left ..,Nat.gcd_dvd_right ..⟩,?_⟩
  intro n hn hn' hd
  by_cases h0 : 0 < a.gcd b
  · exact hn.not_ge (Nat.le_of_dvd h0 (Nat.dvd_gcd hd.1 hd.2))
  · have he := Nat.gcd_eq_zero_iff.mp (Nat.eq_zero_of_not_pos h0)
    simp [he.1,he.2] at hn hn'
    omega

theorem toNat : Primrec Int.toNat := by
  refine (Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.encode
    (Primrec.const 2)) (Primrec.const 0))
    (Primrec.nat_div.comp Primrec.encode (Primrec.const 2)) (Primrec.const 0)).of_eq ?_
  intro z
  cases z with
  | ofNat n => change (if 2*n%2 = 0 then 2*n/2 else 0) = n; split <;> omega
  | negSucc n => change (if (2*n+1)%2 = 0 then (2*n+1)/2 else 0) = 0; split <;> omega

theorem negNat : Primrec (fun z : ℤ => (-z).toNat) := by
  refine (Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.encode
    (Primrec.const 2)) (Primrec.const 0)) (Primrec.const 0)
    (Primrec.succ.comp (Primrec.nat_div.comp Primrec.encode (Primrec.const 2)))).of_eq ?_
  intro z
  cases z with
  | ofNat n =>
    change (if 2*n%2 = 0 then 0 else (2*n/2).succ) = (- (n:ℤ)).toNat
    split <;> omega
  | negSucc n =>
    change (if (2*n+1)%2 = 0 then 0 else ((2*n+1)/2).succ) = n+1
    split <;> omega

theorem subNat : Primrec₂ (fun n m : ℕ => (n:ℤ) - m) := by
  apply Primrec₂.mk
  apply Primrec.encode_iff.mp
  refine (Primrec.ite (Primrec.nat_le.comp Primrec.snd Primrec.fst)
    (Primrec.nat_double.comp (Primrec.nat_sub.comp Primrec.fst Primrec.snd))
    (Primrec.nat_double_succ.comp (Primrec.nat_sub.comp
      (Primrec.nat_sub.comp Primrec.snd Primrec.fst) (Primrec.const 1)))).of_eq ?_
  rintro ⟨a,b⟩
  change (if b ≤ a then 2*(a-b) else 2*(b-a-1)+1) = encode ((a:ℤ)-b)
  split
  · rename_i h
    rw [← Int.ofNat_sub h]
    rfl
  · rw [show (a:ℤ)-b = Int.negSucc (b-a-1) by omega]
    rfl

theorem diff (z : ℤ) : (z.toNat : ℤ) - (-z).toNat = z := by omega

theorem natAbs : Primrec Int.natAbs :=
  (Primrec.nat_add.comp toNat negNat).of_eq (fun z => by omega)

theorem ofNat : Primrec ((↑) : ℕ → ℤ) := by
  exact (subNat.comp Primrec.id (Primrec.const 0)).of_eq fun _ => by simp

theorem negInt : Primrec ((-·) : ℤ → ℤ) :=
  (subNat.comp negNat toNat).of_eq fun _ => by omega

theorem addInt : Primrec₂ ((· + ·) : ℤ → ℤ → ℤ) := by
  apply Primrec₂.mk
  exact (subNat.comp (Primrec.nat_add.comp (toNat.comp Primrec.fst) (toNat.comp Primrec.snd))
    (Primrec.nat_add.comp (negNat.comp Primrec.fst) (negNat.comp Primrec.snd))).of_eq
      fun _ => by omega

theorem subInt : Primrec₂ ((· - ·) : ℤ → ℤ → ℤ) :=
  Primrec₂.mk <| (addInt.comp Primrec.fst (negInt.comp Primrec.snd)).of_eq
    fun _ => (sub_eq_add_neg ..).symm

theorem mulInt : Primrec₂ ((· * ·) : ℤ → ℤ → ℤ) := by
  let m (p : ℤ × ℤ) := p.1.toNat
  let n (p : ℤ × ℤ) := (-p.1).toNat
  let r (p : ℤ × ℤ) := p.2.toNat
  let s (p : ℤ × ℤ) := (-p.2).toNat
  have hm : Primrec m := toNat.comp Primrec.fst
  have hn : Primrec n := negNat.comp Primrec.fst
  have hr : Primrec r := toNat.comp Primrec.snd
  have hs : Primrec s := negNat.comp Primrec.snd
  apply Primrec₂.mk
  refine (subNat.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp hm hr)
    (Primrec.nat_mul.comp hn hs)) (Primrec.nat_add.comp (Primrec.nat_mul.comp hm hs)
    (Primrec.nat_mul.comp hn hr))).of_eq fun p => ?_
  push_cast
  exact Eq.trans (by ring) (congrArg₂ (· * ·) (diff p.1) (diff p.2))

theorem leInt : PrimrecRel ((· ≤ ·) : ℤ → ℤ → Prop) := by
  unfold PrimrecRel
  exact (Primrec.nat_le.comp
    (Primrec.nat_add.comp (toNat.comp Primrec.fst) (negNat.comp Primrec.snd))
    (Primrec.nat_add.comp (toNat.comp Primrec.snd) (negNat.comp Primrec.fst))).of_eq
      fun _ => by omega

end Competing.Alg
