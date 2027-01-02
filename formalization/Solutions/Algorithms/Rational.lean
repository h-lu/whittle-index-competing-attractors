module
public import Solutions.Algorithms.RatCode

/-! Normalization and arithmetic used by finite rational certificate searches. -/
@[expose] public section
set_option autoImplicit false
open Encodable
namespace Competing.Alg

def signedQuot (a : ℤ) (b : ℕ) := (↑(a.toNat / b) : ℤ) - ↑((-a).toNat / b)

theorem signedQuot_exact {a : ℤ} {b : ℕ} (h : (b:ℤ) ∣ a) : signedQuot a b = a / b := by
  unfold signedQuot
  rw [Int.natCast_ediv,Int.natCast_ediv]
  rcases le_total 0 a with ha|ha
  · rw [Int.toNat_of_nonneg ha,show (-a).toNat = 0 by omega]
    simp
  · rw [Int.toNat_of_nonneg (by omega : 0 ≤ -a),show a.toNat = 0 by omega,
      Int.neg_ediv_of_dvd h]
    simp

theorem quot : Primrec₂ signedQuot :=
  Primrec₂.mk <| subNat.comp (Primrec.nat_div.comp (toNat.comp Primrec.fst) Primrec.snd)
    (Primrec.nat_div.comp (negNat.comp Primrec.fst) Primrec.snd)

theorem mkQ : Primrec₂ mkRat := by
  have g : Primrec (fun p : ℤ × ℕ => p.2.gcd p.1.natAbs) :=
    gcd.comp Primrec.snd (natAbs.comp Primrec.fst)
  have h0 : PrimrecPred (fun p : ℤ × ℕ => p.2 = 0) :=
    Primrec.eq.comp Primrec.snd (Primrec.const 0)
  have hn : Primrec (fun p : ℤ × ℕ => (mkRat p.1 p.2).num) := by
    refine (Primrec.ite h0 (Primrec.const 0) (quot.comp Primrec.fst g)).of_eq fun p => ?_
    rw [Rat.num_mkRat,signedQuot_exact (Int.natCast_dvd.mpr (Nat.gcd_dvd_right ..))]
  have hd : Primrec (fun p : ℤ × ℕ => (mkRat p.1 p.2).den) := by
    exact (Primrec.ite h0 (Primrec.const 1) (Primrec.nat_div.comp Primrec.snd g)).of_eq
      fun p => (Rat.den_mkRat ..).symm
  exact Primrec₂.mk <| Primrec.encode_iff.mp <| Primrec.encode.comp (hn.pair hd)

theorem read : Primrec readQ := by
  refine (mkQ.comp Primrec.fst (Primrec.succ.comp Primrec.snd)).of_eq fun p => ?_
  simp [Rat.mkRat_eq_divInt,Rat.divInt_eq_div,readQ]

theorem natQ : Primrec ((↑) : ℕ → ℚ) := by
  refine (mkQ.comp ofNat (Primrec.const 1)).of_eq fun a => ?_
  simp [Rat.mkRat_eq_divInt,Rat.divInt_eq_div]

theorem intQ : Primrec ((↑) : ℤ → ℚ) := by
  refine (mkQ.comp Primrec.id (Primrec.const 1)).of_eq fun a => ?_
  simp [Rat.mkRat_eq_divInt,Rat.divInt_eq_div]

theorem cross : Primrec₂ (fun a b : ℚ => a.num * ↑b.den) :=
  Primrec₂.mk <| mulInt.comp (num.comp Primrec.fst) (ofNat.comp (den.comp Primrec.snd))

theorem addQ : Primrec₂ ((· + ·) : ℚ → ℚ → ℚ) := by
  apply Primrec₂.mk
  refine (mkQ.comp (addInt.comp (cross.comp Primrec.fst Primrec.snd)
    (cross.comp Primrec.snd Primrec.fst)) (Primrec.nat_mul.comp (den.comp Primrec.fst)
    (den.comp Primrec.snd))).of_eq fun p => ?_
  rw [Rat.add_def,Rat.normalize_eq_mkRat]

theorem negQ : Primrec ((-·) : ℚ → ℚ) := by
  exact (mkQ.comp (negInt.comp num) den).of_eq fun p => by
    rw [Rat.neg_def,Rat.mkRat_eq_divInt]

theorem subQ : Primrec₂ ((· - ·) : ℚ → ℚ → ℚ) :=
  Primrec₂.mk <| (addQ.comp Primrec.fst (negQ.comp Primrec.snd)).of_eq
    fun _ => (sub_eq_add_neg ..).symm

theorem mulQ : Primrec₂ ((· * ·) : ℚ → ℚ → ℚ) := by
  apply Primrec₂.mk
  refine (mkQ.comp (mulInt.comp (num.comp Primrec.fst) (num.comp Primrec.snd))
    (Primrec.nat_mul.comp (den.comp Primrec.fst) (den.comp Primrec.snd))).of_eq fun p => ?_
  rw [Rat.mul_def,Rat.normalize_eq_mkRat]

theorem invQ : Primrec (Inv.inv : ℚ → ℚ) := by
  refine (mkQ.comp (Primrec.ite (leInt.comp (Primrec.const 0) num)
    (ofNat.comp den) (negInt.comp (ofNat.comp den))) (natAbs.comp num)).of_eq fun q => ?_
  rw [Rat.mkRat_eq_divInt,Rat.inv_def]
  split
  · rename_i h
    rw [Int.natAbs_of_nonneg h]
  · rename_i h
    rw [← Rat.divInt_neg,show -(q.num.natAbs:ℤ) = q.num by omega]

theorem divQ : Primrec₂ ((· / ·) : ℚ → ℚ → ℚ) :=
  Primrec₂.mk <| (mulQ.comp Primrec.fst (invQ.comp Primrec.snd)).of_eq
    fun _ => (div_eq_mul_inv ..).symm

theorem leQ : PrimrecRel ((· ≤ ·) : ℚ → ℚ → Prop) := by
  unfold PrimrecRel
  exact (leInt.comp (cross.comp Primrec.fst Primrec.snd)
    (cross.comp Primrec.snd Primrec.fst)).of_eq fun _ => (Rat.le_iff ..).symm

theorem ltQ : PrimrecRel ((· < ·) : ℚ → ℚ → Prop) := by
  unfold PrimrecRel
  exact (leQ.comp Primrec.snd Primrec.fst).not.of_eq fun _ => not_le

theorem absQ : Primrec (abs : ℚ → ℚ) := by
  refine (Primrec.ite (leQ.comp (Primrec.const 0) Primrec.id) Primrec.id negQ).of_eq fun q => ?_
  simp only [id]
  split
  · exact (abs_of_nonneg (by assumption)).symm
  · exact (abs_of_neg (by linarith)).symm

theorem maxQ : Primrec₂ (max : ℚ → ℚ → ℚ) :=
  Primrec₂.mk <| (Primrec.ite (leQ.comp Primrec.fst Primrec.snd) Primrec.snd Primrec.fst).of_eq
    fun _ => (max_def ..).symm

theorem minQ : Primrec₂ (min : ℚ → ℚ → ℚ) :=
  Primrec₂.mk <| (Primrec.ite (leQ.comp Primrec.fst Primrec.snd) Primrec.fst Primrec.snd).of_eq
    fun _ => (min_def ..).symm

end Competing.Alg
