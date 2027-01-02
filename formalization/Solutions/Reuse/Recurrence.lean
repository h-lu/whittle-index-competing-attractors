/-
Adapted from Haibo Lu, Whittle singular equilibrium (2026), Apache-2.0.
See licenses/Whittle-NOTICE.txt, licenses/Whittle-Apache-2.0.txt and reports/reuse.tsv.
Changes for competing attractors: selected excerpts, imports, namespaces and names.
-/
module
public import Solutions.Reuse.Powers
public import Solutions.Reuse.Population
public import Solutions.Reuse.Interface

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Competing
namespace Arm
variable {d : ℕ} {D : Arm d}

def single (hD : D.Stochastic) (f : Rule d) : FinChain (State d) where
  P i j := D.P (f i) i j
  nonneg _ _ := hD.nonneg _ _ _
  total _ := hD.total _ _

theorem Recurrent.positive (hR : D.Recurrent) (hD : D.Stochastic) (f : Rule d) :
    (single hD f).Positive := hR f

end Arm

end Competing
