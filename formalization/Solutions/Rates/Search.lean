module
public import Solutions.Rates.Pack

/-! The rate error algorithm on the frozen rate input. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace Competing.Alg
namespace QR
variable {X U : Type} [Primcodable U] {u : X → U}

theorem eight : QR u (fun _ => 8) := ⟨_,PR.const (8:ℚ),fun _ => by norm_num⟩
theorem ten : QR u (fun _ => 10) := ⟨_,PR.const (10:ℚ),fun _ => by norm_num⟩
theorem twelve : QR u (fun _ => 12) := ⟨_,PR.const (12:ℚ),fun _ => by norm_num⟩

end QR
namespace PR
variable {X U : Type} [Primcodable U] {u : X → U} {s : X → RatePack}
  {p : X → Rated} {η : X → ℝ}

theorem rateData (h : PR u s) : PR u (fun x => RatePack.equiv (s x)) :=
  h.map (Primrec.of_equiv (e := RatePack.equiv))

theorem rateN (h : PR u s) : PR u (fun x => (s x).N) := h.rateData.snd.snd.snd.snd

theorem rateD (h : PR u s) : PR u (fun x => (s x).δ) := by
  have hw := h.rateData.snd.snd.fst.passData.snd.snd.snd.snd.snd
  have hv := h.rateData.snd.snd.snd.fst.passData.snd.snd.snd.snd.snd
  exact ((hw.le hv).ite hw hv).congr fun _ => (min_def ..).symm

theorem rateCheck (hi : PR u (fun x => (p x).input)) (hη : QR u η) (hs : PR u s) :
    Test u (fun x => (s x).check (p x) (η x)) := by
  have hh : PR u (fun x => rateInput (p x).A (p x).R) := hi
  have ha := hh.ratePair.fst
  have hr := hh.ratePair.snd
  have h := hs.rateData
  have hk := h.fst
  have he := h.snd.fst
  have hw := h.snd.snd.fst
  have hv := h.snd.snd.snd.fst
  have hN := hs.rateN
  have hg := hw.passGamma.qr
  have hw' := hw.passData.snd.snd.snd
  have hv' := hv.passData.snd.snd.snd
  unfold RatePack.check
  refine Test.and ?_ (((const 0).lt he).and ((he.le (const 1)).and
    ((((QR.eight.mul hk.fst.nr).add QR.twelve).mul he.qr).le hη |>.and
      ((ha.passCheck hr he.qr hw).and
       ((ha.passCheck hr (hg.div QR.eight) hv).and
        ((hw'.snd.fst.nle hN).and ((hv'.snd.fst.nle hN).and
         (((QR.four.mul ((QR.two.mul ha.amp).add QR.ten)).le
          ((hg.div QR.four).square.mul hN.nr)).and
          ((QR.two.mul (hv'.fst.nr.add QR.one)).le ((hg.div QR.two).mul hN.nr))))))))))
  exact Discovery.checked.sub (fun x => ((p x).start,(s x).a))
    ((ha.pair hr.interval.fst).pair hk)

end PR

namespace RatePack

abbrev trial := pairInput (W := RatePack) Query.data

theorem tested : Test trial (fun x => x.2.check x.1.toRated x.1.η) := by
  have h := PR.input trial
  have hi : PR trial (fun x => x.1.input) := h.fst.fst
  have he : PR trial (fun x => x.1.η) := h.fst.snd.unname
  exact hi.rateCheck he.qr h.snd

theorem program : ∃ c : Program, ∀ p : Query, ∃ s : RatePack,
    s.check p.toRated p.η ∧ Prints c p.data (s.N,nameQ s.δ) := by
  have h := (PR.input trial).snd
  exact terminating (W := RatePack) (u := Query.data) (fun p s => s.check p.toRated p.η) (fun _ s => (s.N,nameQ s.δ))
    tested (h.rateN.pair h.rateD.qname) fun p => complete p.toRated (Rat.cast_pos.mpr p.pos)

end RatePack
end Competing.Alg
