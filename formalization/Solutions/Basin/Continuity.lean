module
public import Solutions.Basin.Match

/-! Joint continuity of the finite trajectories and the periodic
state constructed from the scalar schedule. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Finset Topology
namespace Competing
variable {d : ℕ} {Y : Type*} [TopologicalSpace Y] {f : Y → ℝ} {g : Y → V d}

theorem Arm.joint (D : Arm d) : Continuous fun a : ℝ × V d => D.fluid a.1 a.2 := by
  unfold fluid allocation
  fun_prop

theorem Arm.joint_apply (D : Arm d) (hf : Continuous f) (hg : Continuous g) :
    Continuous fun a => D.fluid (f a) (g a) := by
  have hu := D.joint.comp' (hf.prodMk hg)
  exact hu

theorem Arm.joint_iter (D : Arm d) (t : ℕ) : Continuous fun a : ℝ × V d =>
    (D.fluid a.1)^[t] a.2 := by
  induction t with
  | zero => exact continuous_snd
  | succ t ih =>
    simp only [Function.iterate_succ_apply']
    exact D.joint_apply continuous_fst ih

theorem Arm.joint_ranked (D : Arm d) (r) :
    Continuous fun a : ℝ × V d => D.rankedMean r a.1 a.2 := by
  unfold rankedMean ranked
  fun_prop

namespace Memory
variable {m p : ℕ}

theorem continuous_scan (m p) : Continuous (scan m p) :=
  (scan m p).continuous_of_finiteDimensional

theorem Hardware.continuous_y (A : Hardware m p) :
    Continuous fun a : ℝ × V (size m p) => A.y a.1 a.2 :=
  (((continuous_scan m p).comp continuous_snd).sub continuous_fst).div_const _

theorem Hardware.continuous_sim (A : Hardware m p) {u : Y → ℕ → ℝ}
    (hu : ∀ t, Continuous fun a => u a t) (t : ℕ) : Continuous fun a => A.sim (u a) t := by
  induction t with
  | zero => exact continuous_const
  | succ t ih =>
    simp only [sim_step]
    exact (A.arm 0).real.joint_apply
      (((continuous_scan m p).comp' ih).sub (continuous_const.mul (hu t))) ih

end Memory

namespace Calendar
open Memory
variable {n : ℕ}

theorem Board.continuous_mean (B : Board n) (ε θ v t) :
    Continuous fun a : ℝ × Space n => measureAt B ε θ v a.1 a.2 t := by
  have hu := (B.apparatus ε θ).continuous_y.comp' (continuous_fst.prodMk
    (((B.apparatus ε θ).arm v).real.joint_iter t))
  exact hu

theorem continuous_mask {x : Y → Fin n → ℝ} (hx : ∀ i, Continuous fun a => x a i)
    (t i) : Continuous fun a => mask (x a) t i := by
  unfold mask
  cases findSlot n (t % period n)
  · exact continuous_const
  next j => by_cases he : i = j
            · simpa only [he,ite_true] using hx j
            simp only [ite_eq_right he];exact continuous_const

theorem Board.continuous_wave (B : Board n) {x : Y → Fin n → ℝ}
    (hf : Continuous f) (hx : ∀ i, Continuous fun a => x a i) (t) :
    Continuous fun a => B.wave (f a) (x a) t := by
  unfold wave base emitted
  refine Continuous.add ?_ (continuous_const.mul (continuous_finsetSum _ fun k _ =>
    continuous_finsetSum _ fun i _ => (continuous_mask hx _ i).mul continuous_const))
  fun_prop

namespace Circuit
variable {X : Type} [Fintype X] (C : Circuit X) (on : X → Bool) (w δ ε : ℚ) (θ : Trim C.n)

theorem setting_cont (i) : Continuous fun q => C.settingAt on w δ ε θ q i := by
  unfold settingAt state clone locked Hardware.β
  by_cases he : C.group i = C.inp
  · simp only [he,ite_true];fun_prop
  simp only [ite_eq_right he];exact continuous_const

theorem trace_cont (t) : Continuous fun q => C.trace on w δ ε θ q t := by
  have hf : Continuous ((C.rig w δ ε θ).β) := by unfold Hardware.β;fun_prop
  have hv := (C.rig w δ ε θ).continuous_sim
    (u := fun q => reading C.layout w δ ε θ q (C.settingAt on w δ ε θ q))
    (fun t => (C.layout.board w δ).continuous_wave hf (C.setting_cont on w δ ε θ) t) (t+2*span C.n)
  exact hv

end Circuit
end Calendar
end Competing
