module
public import Solutions.Passage.Existence

/-! Parse the frozen domain and rate input. The right branch includes
a list code whose coordinates are unnecessary for the passage search. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Encodable
open scoped Classical
namespace Competing.Alg

structure Rated extends Instance where
  R : Domain d
  valid : R.valid A.real

def Rated.input (p : Rated) := rateInput p.A p.R

structure Query extends Rated where
  η : ℚ
  pos : 0 < η

def Query.data (p : Query) := (p.input,nameQ p.η)

variable {X U : Type} [Primcodable U] {u : X → U} {d : X → ℕ}
  {A : ∀ x, RationalArm (d x)} {R : ∀ x, Domain (d x)}

theorem QR.square {f : X → ℝ} (h : QR u f) : QR u (fun x => f x ^ 2) :=
  (h.mul h).congr fun _ => (sq _).symm

namespace PR

theorem npow {f g : X → ℕ} (hf : PR u f) (hg : PR u g) :
    PR u (fun x => f x ^ g x) := by
  have h : Primrec₂ (fun (a n : ℕ) => (fun b => b*a)^[n] 1) := by
    apply Primrec₂.mk
    exact Primrec.nat_iterate (h := fun p : ℕ × ℕ => fun b => b*p.1) Primrec.snd
      (Primrec.const _) (Primrec₂.mk (Primrec.nat_mul.comp Primrec.snd (Primrec.fst.comp Primrec.fst)))
  refine (hf.bin hg h).congr fun x => ?_
  generalize g x = n
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply',pow_succ,ih]

theorem ratePair (h : PR u (fun x => rateInput (A x) (R x))) :
    PR u (fun x => ((A x).code,(R x).code)) :=
  (h.map Primrec.unpair).congr fun _ => Nat.unpair_pair ..

theorem interval (h : PR u (fun x => (R x).code)) :
    PR u (fun x => (nameQ (R x).lo,nameQ (R x).hi)) := by
  have hp := h.map Primrec.unpair
  let T := (QCode × QCode) × ℕ
  have hl := hp.snd.decode (default : QCode)
  refine ((hp.fst.eq (const 0)).ite (hl.pair hl) (hp.snd.decode (default : T)).fst).congr fun x => ?_
  cases R x <;> simp only [Domain.code,Domain.lo,Domain.hi,T,Segment.code,
    Nat.unpair_pair,one_ne_zero,↓reduceIte,encodek,Option.getD_some]

theorem lo (h : PR u (fun x => (R x).code)) : QR u (fun x => ((R x).lo:ℝ)) :=
  h.interval.fst.unname.qr
theorem hi (h : PR u (fun x => (R x).code)) : QR u (fun x => ((R x).hi:ℝ)) :=
  h.interval.snd.unname.qr

theorem sample (h : PR u (fun x => (R x).code)) {M j : X → ℕ}
    (hm : PR u M) (hj : PR u j) :
    QR u (fun x => Competing.sample (R x).lo (R x).hi (M x) (j x)) :=
  h.lo.max (h.hi.min (hj.nr.div hm.nr))

variable {m : X → MeshPack}

theorem meshData (h : PR u m) : PR u (fun x => MeshPack.equiv (m x)) :=
  h.map (Primrec.of_equiv (e := MeshPack.equiv))

theorem meshU (h : PR u m) (hd : PR u d) : QR u (fun x => (m x).u (d x)) :=
  (hd.radius h.meshData.snd.snd.fst).div QR.two

theorem meshB (h : PR u m) (hd : PR u d) : QR u (fun x => (m x).B (d x)) :=
  ((h.meshData.snd.snd.fst.nadd (const 2)).npow hd).nr

theorem meshCheck (ha : PR u (fun x => (A x).code)) (hr : PR u (fun x => (R x).code))
    (h : PR u m) : Test u (fun x => (m x).check (A x).real (R x)) := by
  have hw := h.meshData
  have hk := hw.fst
  have hz := hw.snd.fst
  have hn := hw.snd.snd.fst
  have hm := hw.snd.snd.snd.fst
  have ht := hw.snd.snd.snd.snd
  unfold MeshPack.check
  refine ((const 0).lt hz).and (((const 0).nlt hm).and
    (((ha.dim.flowL.nr.mul (QR.one.div hm.nr)).le (h.meshU ha.dim)).and ?_))
  apply (hm.nadd (const 1)).enumFin.all
  intro Y V _ v s j hs hj
  have hp := (ht.sub s hs).get hj ([],[])
  exact (ha.sub s hs).mesh ((hr.sub s hs).sample (hm.sub s hs) hj)
    (hz.sub s hs).qr (hk.sub s hs) hp.fst (hn.sub s hs) hp.snd

end PR
end Competing.Alg
