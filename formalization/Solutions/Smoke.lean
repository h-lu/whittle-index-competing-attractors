module
public import Competing.Core
public section
namespace Competing.Solution

theorem lossIdentity {d : ℕ} (D : Arm d) (b : Budget) (ι : Initial d b) :
    D.gap b ι = D.lossW b ι - D.lossOpt b ι := by
  unfold Arm.gap Arm.lossW Arm.lossOpt
  ring

end Competing.Solution
