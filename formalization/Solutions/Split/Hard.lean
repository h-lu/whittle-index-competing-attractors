module
public import Solutions.Split.Block

/-! The loss relative to the fixed supporting-price upper bound is
exponentially small when the strict-split root is minimizing. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Real Filter Topology
open scoped Classical
namespace Competing
variable {d : ℕ} {A : RationalArm d} {q ν γ L : ℝ} {p : V d} {i : State d} {B : Sizes}

theorem horizon_pos (b : Budget) (hg : 0 < γ) : 0 < horizon b γ :=
  Nat.floor_pos.mpr (one_le_exp_iff.mpr (by positivity))

theorem horizon_price (b : Budget) (hg : 0 < γ) (hl : 0 < L) :
    L / horizon b γ ≤ 2*L*b.decay γ := by
  have hp : 0 < (horizon b γ:ℝ) := Nat.cast_pos.mpr (horizon_pos b hg)
  have h1 : 1 ≤ (horizon b γ:ℝ) := by exact_mod_cast horizon_pos b hg
  have hh : exp (γ*b.N) < horizon b γ + (1:ℝ) := Nat.lt_floor_add_one _
  rw [Budget.decay,neg_mul,mul_comm (b.N:ℝ),exp_neg,← div_eq_mul_inv,
    div_le_div_iff₀ hp (exp_pos _)]
  linarith [mul_le_mul_of_nonneg_left
    (show exp (γ*b.N) ≤ 2*horizon b γ by linarith) hl.le]

theorem RationalArm.good.hard_exp (h : A.good) (hq : inDomain A.real q)
    (hp : A.real.Fixed q p) (hi : splitAt q p i)
    (hm : A.real.minimizing q {p}) (hν : A.real.relaxed q = (A.real.gh ν).1 + ν*q)
    (hB : along B q) (ι : (n : ℕ) → Initial d (B n)) :
    expSmall B (fun n => A.real.priceLoss ν (ι n)) := by
  obtain ⟨r,hr,ht⟩ := hp.tube h.standard hi hB hν
  obtain ⟨a,γ,e,ha,hr',hg,he,hh⟩ := hm.tube h.1 h.pos hq hr hB
  obtain ⟨C,hc,hc'⟩ := Arm.residual_upper h.standard ν
  obtain ⟨L,hl,hl'⟩ := h.core hp hB ha ν
  have h1 := (expSmall.decay B hg).scale hB (show 0 ≤ 2*L by positivity)
  have h2 := ((expSmall.decay B he).card hB d).scale hB hc.le
  refine (h1.add h2 hB).mono ?_
  filter_upwards [ht,hh,hl'] with n ht hn hl'
  obtain ⟨v,hv⟩ := h.price_bias ν (ι n)
  change A.real.PriceBias ν (ι n) v at hv
  obtain ⟨x,hx,hx'⟩ := hl' _ v hv
  exact (hv.block h.standard (hx.trans_le hr') hx' hc.le (hc' _) ht
    (horizon_pos _ hg) ((B n).decay_pos e).le (fun y => hn _ y hx)).trans
      (add_le_add_left (horizon_price _ hg hl) _)

end Competing
