module
public import Solutions.Capacity.Slack

/-! Finite-size comparison inequalities on the actual count space.
The lower bound holds without any return-time bound for the selector. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Real Finset
open scoped Classical
namespace Competing.Capacity
open Candidate FinChain
variable {d : ℕ} {b : Budget} {C : Construction d} {a : CountRule d b} {p : Cell d b → ℝ}
  {Q : FinChain (State d)} {G : Cell d b → Prop} {n : ℕ} {e l F D : ℝ}

structure Window (C : Construction d) (Q : FinChain (State d)) (G : Cell d b → Prop)
    (n : ℕ) (e l F : ℝ) : Prop where
  good : C.arm.good
  price : prices C
  rows : C.basic Q
  small : C.separated l
  prob : 0 ≤ e
  outer : ∃ f ∈ Set.Icc (0:ℝ) F, ∀ i, ((Q.collected good.1.1 b).T^n) (miss G) i = f
  reset : ∀ i, ((Q.collected good.1.1 b).T^n) C.short i = C.shortage b
  risk : ∀ i, G i → (Q.collected good.1.1 b).T C.short i ≤ e
  out : ∀ i, G i → (Q.collected good.1.1 b).T (miss G) i ≤ e

structure Repair (C : Construction d) (G : Cell d b → Prop)
    (e D : ℝ) (a : CountRule d b) (hD : C.D.Stochastic) (ha : Legal a) : Prop where
  ok : ∀ i, G i → C.charge a i = C.cheapest * C.short i
  risk : ∀ i, G i → (Arm.kernel hD a ha).T C.short i ≤ e
  out : ∀ i, G i → (Arm.kernel hD a ha).T (miss G) i ≤ e
  hit : (Arm.kernel hD a ha).absorbing G
  time : ∀ i, (Arm.kernel hD a ha).duration G i ≤ D

def multiplier (C : Construction d) (D : ℝ) := 3*(C.cheapest+C.K)*D
def excess (b : Budget) (n : ℕ) (e l F L : ℝ) := F + (n+1:ℝ)*e*(b.N/l*L)

namespace Window
variable (h : Window C Q G n e l F) (ha : Legal a)
  (hs : (Arm.kernel h.good.1 a ha).Balanced p)
include h ha hs

theorem scale :
    0 ≤ av p (C.charge a) ∧
    av p (miss (C.free a)) ≤ b.N/l * av p (C.charge a) := by
  have hv := hs.av_mono (h.small.rare h.good ha)
  rw [map_smul,smul_eq_mul] at hv
  exact ⟨hs.av_nonneg fun i => (Construction.cost h.good (ha i)).1,hv⟩

theorem overhead :
    0 ≤ (n+1:ℝ)*e*av p (miss (C.free a)) ∧
    F + (n+1:ℝ)*e*av p (miss (C.free a)) ≤ excess b n e l F (av p (C.charge a)) := by
  have hv := mul_nonneg (by positivity : 0 ≤ (n+1:ℝ)) h.prob
  exact ⟨mul_nonneg hv (hs.av_nonneg (miss_unit _).1),add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (h.scale ha hs).2 hv)⟩

theorem lower (hd : 1 ≤ D) :
    C.cheapest * C.shortage b ≤ av p (C.charge a) +
      multiplier C D * excess b n e l F (av p (C.charge a)) := by
  obtain ⟨v,hv,he⟩ := h.outer
  have hh := hs.last_low (h.rows.same h.good ha) (C.short_unit b).1 (C.short_unit b).2
    h.prob h.risk h.reset (fun i => (he i).trans_le hv.2)
  have hu := hs.av_mono (Construction.charge_short h.price h.good ha)
  rw [map_smul,smul_eq_mul] at hu
  obtain ⟨h0,h1⟩ := h.overhead ha hs
  have hm : C.cheapest ≤ multiplier C D := by
    have h2 := h.price.2.2.2.2.2.1
    unfold multiplier
    exact le_trans (by linarith [C.K_pos] : C.cheapest ≤ 3*(C.cheapest+C.K))
      (le_mul_of_one_le_right (by linarith [C.K_pos]) hd)
  have hpos := h.price.2.2.2.2.2.1.le
  have h2 := mul_le_mul hm h1 (add_nonneg (hv.1.trans hv.2) h0) (hpos.trans hm)
  linarith [mul_le_mul_of_nonneg_left hh hpos]

theorem upper (hd : 1 ≤ D) (hr : Repair C G e D a h.good.1 ha) :
    av p (C.charge a) ≤ C.cheapest * C.shortage b +
      multiplier C D * excess b n e l F (av p (C.charge a)) := by
  have hc := h.price.2.2.2.2.2.1.le
  have hk := C.K_pos.le
  have hd' := zero_le_one.trans hd
  obtain ⟨v,hv,he⟩ := h.outer
  have hf := hv.1.trans hv.2
  have h1 := hs.last_high (h.rows.same h.good ha) (miss_unit G).1 (miss_unit G).2
    h.prob h.out hr.out he
  have h2 := hs.under_control (h.rows.same h.good ha) (C.short_unit b).1 (C.short_unit b).2
    h.prob h.risk hr.risk h.reset
  have h3 := (hs.lost_time hr.hit hr.time).trans
    (mul_le_mul_of_nonneg_left (h1.trans (add_le_add hv.2 le_rfl)) hd')
  have hb : C.charge a ≤ C.cheapest • C.short + C.K • miss G := by
    intro i
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,miss]
    split
    next hi => rw [hr.ok i hi,mul_zero,add_zero]
    rw [mul_one]
    exact (Construction.cost h.good (ha i)).2.trans
      (le_add_of_nonneg_left (mul_nonneg hc ((C.short_unit b).1 i)))
  have hh := hs.av_mono hb
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at hh
  obtain ⟨h0,hu⟩ := h.overhead ha hs
  let H := D * excess b n e l F (av p (C.charge a))
  have hv' : av p (miss G) ≤ H := h3.trans (mul_le_mul_of_nonneg_left hu hd')
  have h4 : (n+1:ℝ)*e*av p (miss (C.free a)) ≤ H :=
    ((le_add_of_nonneg_left hf).trans hu).trans
      (le_mul_of_one_le_left ((add_nonneg hf h0).trans hu) hd)
  have h5 := mul_le_mul_of_nonneg_left (show av p C.short ≤ C.shortage b + 2*H by linarith) hc
  have h6 := mul_le_mul_of_nonneg_left hv' hk
  have h7 := mul_nonneg hc (h0.trans h4)
  have h8 := mul_nonneg hk (h0.trans h4)
  unfold multiplier
  unfold H at *
  linarith only [hh,h5,h6,h7,h8]

end Window
end Competing.Capacity
