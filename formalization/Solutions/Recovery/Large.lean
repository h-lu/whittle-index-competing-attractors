module
public import Solutions.Barrier.Product

/-! The budget filter records both the size threshold and the implemented
quota restriction. It has exactly the frozen uniform quantifier. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology Real
namespace Competing

def budgets (S : Set ℝ) : Filter Budget :=
  comap Budget.N atTop ⊓ 𝓟 {b | b.alpha ∈ S}

variable {S T : Set ℝ} {p : Budget → Prop} {c : ℝ}

theorem uniformLarge_iff : uniformLarge S p ↔ ∀ᶠ b in budgets S, p b := by
  rw [budgets,eventually_inf_principal]
  constructor
  · rintro ⟨N,hN⟩
    exact ((tendsto_comap.eventually (eventually_ge_atTop N))).mono (fun b => hN b)
  rintro ⟨s,hs,he⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp hs
  exact ⟨N,fun b hb => @he b (hN b.N hb)⟩

theorem uniformLarge.eventually (h : uniformLarge S p) : ∀ᶠ b in budgets S, p b :=
  uniformLarge_iff.mp h

namespace budgets
variable (S)

theorem quota : ∀ᶠ b in budgets S, b.alpha ∈ S :=
  uniformLarge_iff.mp ⟨0,fun _ _ h => h⟩

theorem grow : Tendsto Budget.N (budgets S) atTop :=
  tendsto_comap.mono_left inf_le_left

theorem N : Tendsto (fun b => (b.N:ℝ)) (budgets S) atTop :=
  tendsto_natCast_atTop_atTop.comp (grow S)

theorem decay (hc : 0 < c) : Tendsto (fun b => b.decay c) (budgets S) (𝓝 0) := by
  simpa only [Function.comp_def,Budget.decay,neg_mul,mul_comm c] using
    tendsto_exp_neg_atTop_nhds_zero.comp ((N S).const_mul_atTop hc)

theorem exponential (hc : 0 < c) : Tendsto (fun b => exp (c*b.N)) (budgets S) atTop :=
  tendsto_exp_atTop.comp ((N S).const_mul_atTop hc)

theorem mono {S} (h : T ⊆ S) : budgets T ≤ budgets S :=
  inf_le_inf_left _ (principal_mono.mpr (fun _ hb => h hb))

end budgets
end Competing
