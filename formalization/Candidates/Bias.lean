module
public import Competing.Bias

/-! Unproved intermediate statements for recovery. The full first comparison of
Lemma 7.2 with the separate window probability in Appendix D stays in the plan. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology
namespace Competing.Candidate

variable {d : ℕ}

/-- Equations (7.4) and (7.10) for arbitrary history-dependent policies. -/
def performance (C : Construction d) : Prop :=
  ∀ b : Budget, b.alpha ∈ C.J.closed → ∀ ι : Initial d b,
    (∃! h, C.poisson ι h) ∧
    ∀ h, C.poisson ι h → ∀ σ,
      C.D.upper σ ι - C.D.wValue b ι = limsup (C.advantageAverage ι h σ) atTop

/-- Consequences of (7.6)–(7.8), measured against the actual worst hitting time.
The mean from each starting count in A₁ is bounded above by T₀ by definition. -/
def biasEnds (C : Construction d) : Prop :=
  ∀ ε : ℝ, 0 < ε → uniformLarge C.J.closed fun b =>
    (∃ m, ValidCounts b m ∧ proportions b m ∈ C.A₁ b.alpha) ∧
    ∀ (ι : Initial d b) h, C.poisson ι h →
      relative ε (span b h) (C.scale b ι) ∧ ∀ x, ValidCounts b x →
        (proportions b x ∈ C.A₀ → |h x| ≤ ε * C.T₀ b) ∧
        (proportions b x ∈ C.A₁ b.alpha →
          relative ε (C.D.meanHit b C.A₀ x) (C.T₀ b) ∧
          |h x - C.scale b ι| ≤ ε * C.T₀ b)

/-- Equation (7.9). Here the swapped allocation has integer per-state counts. -/
def dropOnTrigger (C : Construction d) : Prop :=
  ∀ ε : ℝ, 0 < ε → uniformLarge C.J.closed fun b =>
    ∀ (ι : Initial d b) h, C.poisson ι h → ∀ x, ValidCounts b x →
      proportions b x ∈ C.trigger →
      relative ε (C.advantage ι h x (byRank b C.pulseRank x)) (C.scale b ι)

/-- End of §7, at each size. The frontier at zero is identified separately. -/
def slopeAtZero (C : Construction d) : Prop :=
  ∀ b : Budget, b.alpha ∈ C.J.closed → ∀ (ι : Initial d b) h, C.poisson ι h →
    ∃ M : ℝ, IsGreatest {v | ∃ x a, Feasible b x a ∧ C.advantage ι h x a = v} M ∧
      Tendsto (fun δ => C.D.frontier b ι δ / δ) (𝓝[>] 0) (𝓝 M)

def recoveryLemmas (C : Construction d) : Prop :=
  performance C ∧ biasEnds C ∧ dropOnTrigger C ∧ slopeAtZero C

end Competing.Candidate
