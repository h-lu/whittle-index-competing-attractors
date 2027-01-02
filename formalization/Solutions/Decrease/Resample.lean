module
public import Solutions.Decrease.Lower
public import Solutions.Decrease.Ratios

/-! Resample entire columns at fixed population size for any two quotas with enough separation. The comparison constants are fixed before either budget. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace Competing
open Memory

open Candidate

namespace Calendar
open Assembly
variable {I : Type} [Fintype I] {S : Spec I}
open Filter Topology Real
namespace Plant
variable {P : Plant S} {η r : ℝ} {b : Budget} {h : P.Pilot η r}
  {ρ ε K : ℝ}
local notation "ℓ" => period P.n
local notation "conv" => budgets P.model.J.closed
local notation "L₀" => (ℓ:ℝ)
local notation "p₀" => P.model.selectProb (P.reading b)
local notation "δ₀" => ε/2/L₀
local notation "K₀" => P.model.K
local notation "f₀" => Timing.fee K b.N

open Scale Colony
variable {A c q q' x : ℝ} {b' : Budget}
local notation "α₁" => Scale.rare P.δ P.ε
local notation "M₀" => P.model.T₀ b
local notation "M₁" => P.model.T₀ b'
local notation "α₀" => h.toExperiment
local notation "r₀" => Experiment.rN (α₀) b
local notation "r₁" => Experiment.rN (α₀) b'
local notation "time₀" => Experiment.time (α₀) b
local notation "time₁" => Experiment.time (α₀) b'
local notation "W" => Island.raw P.n P.δ P.ε b.N


def comparable {P : Plant S} {η r : ℝ} (h : P.Pilot η r) (A : ℝ) (b : Budget) :=
  0 < h.toExperiment.rN b ∧ 0 < P.model.T₀ b ∧
  h.toExperiment.time b ≤ A*b.N*P.model.T₀ b ∧
  P.model.T₀ b ≤ 96*h.toExperiment.time b

theorem Pilot.compare (h : P.Pilot η r) (hc : Prepared P.model) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ b in conv, comparable h A b := by
  obtain ⟨a,ρ,hr,hw⟩ := h.watch
  let e := (P.model.cycleCost-1)/4
  have he : 0 < e := by unfold e;linarith [hc.data.cycle]
  have hk := P.model.K_pos
  refine ⟨2*(1+P.model.K)/e,by positivity,?_⟩
  filter_upwards [hw,h.wait_upper hc hw hr,h.wait_lower hc hw hr,h.comparison,
    (budgets.grow _).eventually (h.scene.grow.eventually (eventually_ge_atTop a)),
    h.toExperiment.positive,h.toExperiment.clocks] with b hs hu hl hd ha hp ht
  have hm := ha.trans hs.observe.width
  rw [Nat.cast_add] at hu hl
  have hh := Decrease.compare b.N_real rfl (Attempt.Short.unit_le b.N_pos)
    (Nat.cast_le.mpr hm) hd.1 hd.2 ((Scale.pos ..).trans_le ht.1) he hl hu (Nat.cast_nonneg _)
  have ht' := mul_pos hs.time_pos he
  rw [Nat.cast_add] at ht'
  exact ⟨hp,pos_of_mul_pos_right (pos_of_mul_pos_right (ht'.trans_le hl)
    (by norm_num)) (by positivity),hh⟩

theorem pair (hh : comparable h A b) (hh' : comparable h A b') (he : b.N = b'.N)
    (ht : r₀ ≤ r₁*b.decay c)
    (hx : 96*A*b.decay c*b.N ≤ b.decay (c/2)) :
    c/2 ≤ log (M₀) / b.N - log (M₁) / b'.N := by
  have hu : time₁ = W/(r₁) := by rw [he];rfl
  have hs := Decrease.separate hh.2.2.1 hh'.2.2.2 hh.1 hh'.1 (Nat.cast_nonneg W)
    ht (b.decay_pos _).le rfl hu hh.2.1.le hx
  rw [← he];exact Decrease.log_compare hh.2.1 hh'.2.1 hs

theorem Pilot.separation (h : P.Pilot η r) (hc : Prepared P.model)
    (hx : 0 < x) (hx' : x ≤ 1) :
    ∀ᶠ b in conv, ∀ b' : Budget, b'.alpha ∈ P.model.J.closed →
      b.N = b'.N → b.alpha+2*x ≤ b'.alpha →
      x*α₁/3/2 ≤ log (P.model.T₀ b)/b.N - log (P.model.T₀ b')/b'.N := by
  obtain ⟨A,ha,hg⟩ := h.compare hc
  obtain ⟨N,hN⟩ := uniformLarge_iff.mpr hg
  have hr : 0 < α₁ := h.scene.rates.pos.trans h.scene.rates.sparse
  have hv : 0 < x*α₁/3 := by positivity
  filter_upwards [hg,(budgets.grow _).eventually (eventually_ge_atTop N),
    (budgets.grow _).eventually h.scene.strict,Decrease.absorb _ hv ha.le,
    ((budgets.N _).const_mul_atTop hx).eventually (eventually_ge_atTop 2)]
      with b hh hn hs hu hy b' hb' he hx''
  refine pair hh (hN b' (hn.trans_eq he) hb') he ?_ hu
  have hq := (h.toExperiment.fit hb').quota
  unfold Budget.alpha at hx''
  unfold Experiment.rN
  rw [← he] at hq hx'' ⊢
  rw [Budget.decay,neg_mul,mul_comm (b.N:ℝ),← neg_mul]
  exact hs _ _ hq x hx hx' hy (by
    rw [le_div_iff₀ b.N_real,add_mul,div_mul_cancel₀ _ b.N_real.ne'] at hx''
    linarith only [hx''])

end Plant
end Calendar
end Competing
