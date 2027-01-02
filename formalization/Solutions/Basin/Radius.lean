module
public import Solutions.Basin.Regions
public import Solutions.Recurrence.Rational

/-! Choice of a rational common radius and rationality of the
centre selected at zero offset. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology
namespace Competing

theorem RationalArm.landing_rational {d : ℕ} {A : RationalArm d} {x : V d} {r : ℝ}
    (hD : A.real.Stochastic) {q : ℚ} (hq : (q:ℝ) ∈ Set.Icc 0 1)
    (hx : simplex x) (hr : 0 < r) (k : ℕ)
    (hl : ∀ y ∈ ball x r, (A.real.fluid q)^[k] y = x) : ∃ z : QVec d, realVec z = x := by
  obtain ⟨L,hL⟩ := rat_retraction
  obtain ⟨n,hv,he,ht⟩ := ((Retract.valid hL hx).and ((Retract.iter hL hD hx hq k).and
    ((Retract.close L x).eventually (gt_mem_nhds hr)))).exists
  rw [hl x ⟨hx,by simpa using hr.le⟩,hl _ ⟨hv,le_of_lt ht⟩] at he
  refine ⟨fun i => L (x i),?_⟩
  ext i
  have hi : Retract.tilt L n (x i) = x i := congrArg (fun z : V d => z i) he.symm
  rw [Retract.tilt_apply,add_eq_left] at hi
  exact sub_eq_zero.mp ((mul_eq_zero.mp hi).resolve_left (meshError_pos n).ne')

namespace Calendar
open Memory
variable {n : ℕ}

def land : ℕ := 6000
theorem land_pos : 0 < land := by decide
theorem land_bound (n) : memory n+3+span n ≤ land*period n := by
  have := length_pos n
  have := span_eq n
  unfold land span at *;omega

theorem land_same (n t : ℕ) : t+land*period n ≡ t [MOD period n] := by
  simp

theorem pulse_lt (n) : pulse n < period n := by unfold pulse period half;omega

namespace Circuit
variable {X : Type} [Fintype X] {C : Circuit X} {on : X → Bool} {w δ ε a : ℚ}
  {θ : Trim C.n}

structure Radius (C : Circuit X) (on : X → Bool) (w δ ε : ℚ) (θ : Trim C.n) (a : ℚ) : Prop where
  pos : 0 < a
  small : a ≤ ε*δ/2
  landings : ∀ q, inBand δ ε q → ∀ r, ∀ x ∈ ball (C.trace on w δ ε θ q r) a,
    (((C.rig w δ ε θ).arm (C.values on w δ ε)).real.fluid q)^[land*period C.n] x =
      C.trace on w δ ε θ q r

def centerPt (C : Circuit X) (on : X → Bool) (w δ ε θ) :=
  C.trace on w δ ε θ (1/2) (pulse C.n)

namespace Setting
variable (h : C.Setting on) (hp : C.layout.Room w δ)
    (hb : (C.layout.board w δ).Built ε θ)
include h hp hb

theorem radius :
    ∀ᶠ e : ℝ in 𝓝 0, ∀ a : ℚ, 0 < a → (a:ℝ) ≤ e → C.Radius on w δ ε θ a := by
  have he : 0 < (ε:ℝ) := hb.legal.eps_real
  have hd : 0 < (δ:ℝ) := hp.lower
  have hm : 0 < (ε:ℝ)*δ/2 := by positivity
  filter_upwards [h.uniform hp hb (C.values on w δ ε) (land_bound _),eventually_lt_nhds hm]
    with e hu hl
  intro a ha he'
  refine ⟨ha,by exact_mod_cast (he'.trans hl.le),fun q hq r x hx => ?_⟩
  have hc := h.cycle hp hb hq
  have hh (i j : ℕ) (he : i ≡ j [MOD period C.n]) :
      C.trace on w δ ε θ q i = C.trace on w δ ε θ q j := hc.periodic he
  have hr := Nat.mod_modEq r (period C.n)
  exact (hu _ (Nat.mod_lt r (length_pos _)) q hq x ⟨hx.1,by rw [hh _ _ hr];exact hx.2.trans he'⟩).trans
    (hh _ _ ((land_same ..).trans hr))

omit h in
theorem half_band : inBand δ ε (1/2) :=
  ⟨le_rfl,le_add_of_nonneg_right (div_nonneg (mul_nonneg hb.legal.eps_real.le hp.lower.le)
    (by norm_num))⟩

theorem rational (ha : C.Radius on w δ ε θ a) :
    ∃ c : Values C.n, realVec c = C.centerPt on w δ ε θ := by
  have hq : inBand δ ε (1/2) := half_band hp hb
  have hx : simplex (C.centerPt on w δ ε θ) := (h.cycle hp hb hq).simplex (pulse C.n)
  apply RationalArm.landing_rational (hb.legal.stochastic (C.values on w δ ε))
    (q := 1/2) (by norm_num) hx (Rat.cast_pos.mpr ha.pos) (land*period C.n)
  push_cast
  exact ha.landings _ hq (pulse C.n)

end Setting
end Circuit
end Calendar
end Competing
