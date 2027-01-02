module
public import Solutions.Algorithms.Integer

/-! Equip the existing Mathlib rational encoding with primitive recursiveness.
The paper's external QCode subtracts one from the denominator. -/
@[expose] public section
set_option autoImplicit false
open Encodable
namespace Competing.Alg

theorem enc_rat (q : ℚ) : encode q = encode (q.num,q.den) := rfl

theorem dec_rat (a : ℤ) (b : ℕ) :
    encode (@decode ℚ _ (encode (a,b))) =
    if 0 < b ∧ a.natAbs.Coprime b then (encode (a,b)).succ else 0 := by
  by_cases h : 0 < b ∧ a.natAbs.Coprime b
  · let q : ℚ := ⟨a,b,h.1.ne',h.2⟩
    rw [ite_eq_left h,show encode (a,b) = encode q from rfl,encodek,encode_some]
  · rw [ite_eq_right h]
    have he : (@decode ℚ _ (encode (a,b))) = none := by
      unfold Rat.instEncodable
      rw [decode_ofEquiv,decode_sigma_val,encode_prod_val,Nat.unpair_pair,encodek]
      change Option.map _ (Option.map _ (decodeSubtype (P := fun n => 0 < n ∧ a.natAbs.Coprime n)
        (encode b))) = none
      simp [decodeSubtype,h]
    rw [he,encode_none]

scoped instance ratPrim : Primcodable ℚ where
  prim := by
    apply Primrec.nat_iff.mp
    have hp : PrimrecPred (fun x : ℤ × ℕ => 0 < x.2 ∧ x.1.natAbs.Coprime x.2) :=
      (Primrec.nat_lt.comp (Primrec.const 0) Primrec.snd).and
        (Primrec.eq.comp (gcd.comp (natAbs.comp Primrec.fst) Primrec.snd) (Primrec.const 1))
    refine ((Primrec.ite hp (Primrec.succ.comp Primrec.encode) (Primrec.const 0)).comp
      (Primrec.ofNat (ℤ × ℕ))).of_eq fun n => ?_
    simpa only [Prod.mk.eta, Denumerable.encode_ofNat] using
      (dec_rat (Denumerable.ofNat (ℤ × ℕ) n).1 (Denumerable.ofNat (ℤ × ℕ) n).2).symm

theorem fields : Primrec (fun q : ℚ => (q.num,q.den)) := Primrec.encode_iff.mp Primrec.encode
theorem num : Primrec Rat.num := Primrec.fst.comp fields
theorem den : Primrec Rat.den := Primrec.snd.comp fields
theorem name : Primrec nameQ := num.pair (Primrec.nat_sub.comp den (Primrec.const 1))

@[simp] theorem read_name (q : ℚ) : readQ (nameQ q) = q := by
  simp only [nameQ,readQ,Nat.cast_pred q.den_pos,sub_add_cancel,Rat.num_div_den]

end Competing.Alg
