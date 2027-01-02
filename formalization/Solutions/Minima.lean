module
public import Solutions.Costs.Trees
public import Solutions.Optimizer.Unique

/-! Attainment on the precise domains used by the positive theory. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Competing

theorem RationalArm.good.has_orbit {d : ℕ} {A : RationalArm d} (h : A.good)
    {q : ℝ} (hq : q ∈ Set.Ioo (0:ℝ) 1) : ∃ E, A.real.orbit q E :=
  ⟨_,(h.equilibrium_spec hq).orbit⟩

theorem Solution.proves_minimaExist : Candidate.minimaExist := by
  intro d A h q hq
  refine ⟨fun x y hx hy => Arm.oneCost_attained h.pos q hx hy,fun hf =>
    ⟨hf.orbits h.1, Arm.minimizing_exists hf h.1 (h.has_orbit hq),
      fun E he => ⟨Arm.tree_nonneg h.1 h.pos q E,Arm.u_nonneg hf h.1 he⟩,
      fun y _ => Arm.rate_min hf h.1 (h.has_orbit hq) y⟩⟩

end Competing
