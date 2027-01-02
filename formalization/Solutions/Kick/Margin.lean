module
public import Solutions.Kick.Return

/-! Simultaneous strict inequalities for displacement, landing and
avoidance, including the last observed image. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology Function
namespace Competing.Calendar.Kick
variable {d k : ℕ} {D : Arm d} {p z : V d} {r : State d → ℕ} {q a : ℝ} {i : State d}

def post (D : Arm d) (r : State d → ℕ) (q : ℝ) (x : V d) (j : ℕ) :=
  (D.fluid q)^[j] (D.rankedMean r q x)

def change (r : State d → ℕ) (i) (q) (x : V d) :=
  |ranked r q x i - Arm.allocation q x i|

def Steers (D : Arm d) (r : State d → ℕ) (i) (z p : V d) (a : ℝ) (k : ℕ)
    (e q : ℝ) (x : V d) :=
  2*e < change r i q x ∧ tv (post D r q x k) p + 2*e < a ∧
    ∀ j < k+1, 2*e < tv (post D r q x j) z

theorem post_cont (D : Arm d) (r j) :
    Continuous fun b : ℝ × V d => post D r b.1 b.2 j := by
  have hc := (D.joint_iter j).comp' (continuous_fst.prodMk (D.joint_ranked r))
  exact hc

theorem change_cont (r : State d → ℕ) (i) :
    Continuous fun b : ℝ × V d => change r i b.1 b.2 := by
  unfold change ranked Arm.allocation
  fun_prop

theorem avoids {n} (hd : D.Stochastic) (hv : D.period q z n) (hn : 1 < n)
    (hp : D.fluid q p = p) (he : post D r q z k = p) (j) (hj : j < k+1) :
    post D r q z j ≠ z := by
  intro hh
  have hs : (D.fluid q)^[k-j] z = p := by
    conv_lhs => rw [← hh,post,← iterate_add_apply,Nat.sub_add_cancel (by omega : j ≤ k)]
    exact he
  have ht := hv.on_sites hd (hv.iter_mem (k-j))
  rw [hs] at ht
  exact ht.2.2.2 1 one_pos hn hp

theorem robust {n} (hd : D.Stochastic) (hv : D.period q z n) (hn : 1 < n)
    (hp : D.fluid q p = p) (he : post D r q z k = p) (ha : 0 < a)
    (hi : 0 < change r i q z) :
    ∀ᶠ b : ℝ × ℝ × V d in 𝓝 (0,q,z), Steers D r i z p a k b.1 b.2.1 b.2.2 := by
  have ht : Continuous fun b : ℝ × ℝ × V d => 2*b.1 := by fun_prop
  have hx := (change_cont r i).comp' (continuous_snd (X := ℝ))
  have hu (j : ℕ) (u : V d) : Continuous fun b : ℝ × ℝ × V d => tv (post D r b.2.1 b.2.2 j) u :=
    tv_continuous.comp' (((post_cont D r j).comp' continuous_snd).prodMk continuous_const)
  refine Eventually.and ?_ (Eventually.and ?_ ?_)
  · exact ht.continuousAt.eventually_lt hx.continuousAt (by simpa)
  · exact ((hu k p).add ht).continuousAt.eventually_lt continuousAt_const
      (by simpa [he])
  refine near_all fun j hj => ?_
  exact ht.continuousAt.eventually_lt (hu j z).continuousAt
    (by simpa only [mul_zero] using tv_pos (avoids hd hv hn hp he j hj))

theorem neighborhood {P : ℝ → ℝ → V d → Prop}
    (h : ∀ᶠ b : ℝ × ℝ × V d in 𝓝 (0,q,z), P b.1 b.2.1 b.2.2) :
    ∀ᶠ e : ℝ in 𝓝 0, 0 ≤ e → ∀ u, |u-q| ≤ e → ∀ x, tv x z ≤ e → P e u x := by
  obtain ⟨s,hs,hh⟩ := Metric.eventually_nhds_iff.mp h
  filter_upwards [eventually_lt_nhds (_root_.half_pos hs)] with e he h₀ u hu x hx
  refine hh (y := (e,u,x)) ?_
  rw [Prod.dist_eq,Prod.dist_eq,Real.dist_eq,Real.dist_eq,sub_zero,abs_of_nonneg h₀,dist_eq_norm]
  exact max_lt (by linarith) (max_lt (by linarith) ((tv_norm _ _).trans_lt (by linarith)))

end Competing.Calendar.Kick
