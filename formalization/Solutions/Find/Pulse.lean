module
public import Solutions.Find.Rank

/-! Tests only along one exact rational trajectory at quota one
half suffice to certify the entire pulse ball. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace Competing
open Memory
namespace Calendar
variable {n t : ℕ} {P : Layout n} {w κ δ ε : ℚ} {β q : ℝ}

namespace Kick
open Filter Topology
variable {d : ℕ} {D : Arm d} {x y p : V d} {r : State d → ℕ} {i : State d}
  {a e : ℚ} {k : ℕ}

def cushion (d k : ℕ) := (gain d)^(k+1)+2

def Guard (D : Arm d) (r : State d → ℕ) (i) (y p : V d) (a : ℚ) (k : ℕ) (e : ℚ) :=
  0 < e ∧ 2*e < a ∧
  (4*(d:ℝ)+8)*e < change r i (1/2) y ∧
  tv (post D r (1/2) y k) p + cushion d k*(e:ℝ) < a ∧
  ∀ j < k+1, (cushion d k:ℝ)*e < tv (post D r (1/2) y j) y

theorem Guard.sound (hh : Guard D r i y p a k e) (h : D.Stochastic)
    (hq : |q-1/2| ≤ (e:ℝ)) (hx : tv x y ≤ e) : Steers D r i y p a k e q x := by
  obtain ⟨_,_,hc,hp,hu⟩ := hh
  have hv (j) (hj : j ≤ k) := post_bound h hx hq r hj
  have he : (cushion d k:ℝ) = (gain d:ℝ)^(k+1)+2 := by simp [cushion]
  rw [he] at hp
  refine ⟨by linarith [change_bound hx hq r i],?_,fun j hj => ?_⟩
  · linarith [hv k le_rfl,tv_triangle (post D r q x k) (post D r (1/2) y k) p]
  have hv' := hu j hj
  rw [he] at hv'
  have hl := tv_triangle (post D r (1/2) y j) (post D r q x j) y
  rw [tv_symm _ (post D r q x j)] at hl
  linarith [hv j (by omega)]

theorem guard_exists (h : D.Stochastic) (hy : D.period (1/2) y n) (hn : 1 < n)
    (hp : D.fluid (1/2) p = p) (he : post D r (1/2) y k = p) (ha : 0 < a)
    (hi : 0 < change r i (1/2) y) :
    ∃ e : ℚ, Guard D r i y p a k e := by
  have ha' := Rat.cast_pos (K := ℝ) |>.mpr ha
  let c := (cushion d k:ℝ)
  let b := 4*(d:ℝ)+8
  have hl : ∀ᶠ e : ℝ in 𝓝 0, 2*e < a ∧ b*e < change r i (1/2) y ∧
      c*e < a ∧ ∀ j < k+1, c*e < tv (post D r (1/2) y j) y := by
    have ht (x y : ℝ) (hy : 0 < y) : ∀ᶠ e : ℝ in 𝓝 0, x*e < y :=
      (continuous_const.mul continuous_id).continuousAt.eventually_lt continuousAt_const
        (by simpa)
    exact (ht _ _ ha').and ((ht _ _ hi).and ((ht _ _ ha').and (near_all fun j hj =>
      ht _ _ (tv_pos (avoids h hy hn hp he j hj)))))
  obtain ⟨s,hs,hv⟩ := Metric.eventually_nhds_iff.mp hl
  obtain ⟨e,he',hu⟩ := exists_rat_btwn hs
  obtain ⟨h1,h2,h3,h4⟩ := hv (y := e) (by rw [Real.dist_eq,sub_zero,abs_of_pos he'];exact hu)
  refine ⟨e,Rat.cast_pos.mp he',by exact_mod_cast h1,h2,?_,h4⟩
  rw [he,tv_self,zero_add]
  exact h3

end Kick

namespace Circuit
variable {X : Type} [Fintype X] {C : Circuit X} {on : X → Bool}
  {θ : Trim C.n} {v : Values C.n} {i : Fin C.n}

open Kick

def pulseTest (C : Circuit X) (on : X → Bool) (w δ ε : ℚ) (θ : Trim C.n)
    (c : Values C.n) (a : ℚ) (k : ℕ) (e : ℚ) :=
  let A := C.rig w δ ε θ
  Guard (A.arm (C.values on w δ ε)).real (kick (2*C.n) (memory C.n))
    (C₁ (2*C.n) (memory C.n)) (realVec c) A.π a k e

namespace Setting
variable {c : Values C.n} {a e : ℚ} {k : ℕ}
    (hb : (C.layout.board w δ).Built ε θ)
    (hc : realVec c = C.centerPt on w δ ε θ)
include hb hc

theorem steering (hh : C.pulseTest on w δ ε θ c a k e) :
    C.Steering on w δ ε θ a e := by
  unfold pulseTest at hh
  dsimp only at hh
  rw [hc] at hh
  exact ⟨hh.1,hh.2.1,k,fun _ hq _ hx =>
    hh.sound (hb.legal.stochastic _) hq hx⟩

theorem pulse_exists (h : C.Setting on) (hw : Tuned C.layout w κ δ)
    {i} (hi : C.Alarm i) (ha : 0 < a) :
    ∃ (k : ℕ) (e : ℚ), C.pulseTest on w δ ε θ c a k e := by
  have ht := h.cycle hw.room hb (half_band hw.room hb)
  let v := C.values on w δ ε
  obtain ⟨k,hk⟩ := returns ht hw hi v
  refine ⟨k,?_⟩
  simp only [pulseTest,hc,centerPt,trace]
  exact guard_exists (hb.legal.stochastic v) (ht.period_exact v (pulse C.n)) (long _)
    (hb.half_fixed v) hk ha ht.acts

end Setting
end Circuit
end Calendar
end Competing
