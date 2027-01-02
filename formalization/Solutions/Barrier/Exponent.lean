module
public import Solutions.Barrier.Product

/-! Common effective size bound for Theorem 8.2(2). The search simultaneously
checks both passage computations and absorbs a logarithmic error. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology Real
namespace Competing
namespace Alg

abbrev Precision := {e : ℚ // 0 < e}
def Precision.input (e : Precision) := nameQ e.val
def Precision.half (e : Precision) := (e.val:ℝ)/2

theorem RatePack.timeProgram (p : Rated) (m L : ℕ) :
    ∃ c : Program, ∀ e : Precision, ∃ s : RatePack, ∃ N : ℕ,
      s.check p e.half ∧ s.N ≤ N ∧ L ≤ N ∧ (4*(m:ℝ))^2 ≤ e.half^2*N ∧
      Prints c e.input N := by
  let test := fun (e : Precision) (u : RatePack × ℕ) =>
    u.1.check p e.half ∧ u.1.N ≤ u.2 ∧ L ≤ u.2 ∧ (4*(m:ℝ))^2 ≤ e.half^2*u.2
  let trial := pairInput (W := RatePack × ℕ) Precision.input
  have h := PR.input trial
  have he : QR trial (fun x => x.1.half) := h.fst.unname.qr.div QR.two
  have ht : Test trial (fun x => test x.1 x.2) :=
    (PR.rateCheck (p := fun _ => p) (PR.const _) he h.snd.fst).and
      ((h.snd.fst.rateN.nle h.snd.snd).and (((PR.const L).nle h.snd.snd).and
        ((QR.four.mul (PR.const m).nr).square.le (he.square.mul h.snd.snd.nr))))
  have hall (e : Precision) : ∃ u, test e u := by
    have hpos := half_pos (Rat.cast_pos.mpr e.property : (0:ℝ) < e.val)
    obtain ⟨s,hs⟩ := complete p hpos
    obtain ⟨N,hN,hl,hb⟩ := ((eventually_ge_atTop s.N).and
      ((eventually_ge_atTop L).and (nat_large (pow_pos hpos 2) ((4*m:ℝ)^2)))).exists
    exact ⟨(s,N),hs,hN,hl,hb⟩
  obtain ⟨c,hc⟩ := terminating (u := Precision.input) test (fun _ u => u.2) ht h.snd.snd hall
  refine ⟨c,fun e => ?_⟩
  obtain ⟨⟨s,N⟩,⟨hs,hN,hl,hb⟩,hp⟩ := hc e
  exact ⟨s,N,hs,hN,hl,hb,hp⟩

end Alg
open Alg Candidate

variable {d : ℕ} {C : Construction d}

theorem Candidate.transfer.exponents (h : transfer C) (hm : twoMinima C)
    (hr : regions C) (hl : localStructure C) (ha : C.entrances) (ht : triggerLaw C) :
    exponentLaw C := by
  obtain ⟨R,hR,hI⟩ := hl.domain
  obtain ⟨m,M,hM⟩ := h.log_product ht
  obtain ⟨L,hL⟩ := eventually_atTop.1 (nat_large (Rat.cast_pos.mpr hr.1) (d:ℝ))
  obtain ⟨c,hc⟩ := RatePack.timeProgram ⟨⟨d,C.arm,h.1.1⟩,R,hR⟩ m (max M L)
  refine ⟨c,fun e he => ?_⟩
  obtain ⟨s,N,hs,hn,hml,hb,hp⟩ := hc ⟨e,he⟩
  refine ⟨N,hp,fun b hN hq => ?_⟩
  obtain ⟨hm',hl'⟩ := max_le_iff.mp (hml.trans hN)
  have hr' := (div_le_iff₀ b.N_real).mpr (hL _ hl')
  obtain ⟨_,hT,hu⟩ := ha.time_log hm h.1.1 hr hl hR hq (hI.symm ▸ hq) hr' hs (hn.trans hN)
  change |log (C.T₀ b)/b.N - C.B₀ b.alpha| ≤ (e:ℝ)/2 at hu
  have hpos : (0:ℝ) < e := Rat.cast_pos.mpr he
  refine ⟨hT,hu.trans (half_le_self hpos.le),fun ι => ?_⟩
  obtain ⟨hd,hh⟩ := hM b hm' (C.J.inside_closed (hl.2.1 hq)) hT ι
  have hh' := log_test b.one_le (Nat.cast_nonneg m) (half_pos hpos).le
    (hb.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hN) (sq_nonneg _)))
  have hprod := (div_le_div_of_nonneg_right hh b.N_real.le).trans hh'
  rw [log_mul hd.ne' hT.ne',← abs_of_pos b.N_real,← abs_div,
    add_div] at hprod
  rw [neg_div]
  refine ⟨hd,abs_le.mpr ?_⟩
  constructor <;> linarith [abs_le.mp hprod,abs_le.mp hu]

end Competing
