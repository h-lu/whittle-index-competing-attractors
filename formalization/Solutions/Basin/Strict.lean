module
public import Solutions.OrbitCost.Mean

/-! Strict readings on the locked orbit. Only the input gates at
their own slots can respond to an arbitrarily small perturbation.
The subsequent input readings will be fixed by the delay equation. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology
namespace Competing.Calendar
variable {n : ℕ} {B : Board n} {y : ℝ} {i : Fin n}

theorem Board.Valid.strict_cut (h : B.Valid)
    (hs : y < (B.start i:ℝ) ∨ (B.start i:ℝ) + B.lam < y) :
    ∀ᶠ s in 𝓝 y, B.z i s = B.z i y := by
  rcases hs with hl|hr
  · have he (s : ℝ) (hs : s < B.start i) : B.z i s = 0 :=
      read_zero (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs.le) h.lam.le)
    exact (gt_mem_nhds hl).mono fun s hu => (he s hu).trans (he y hl).symm
  have he (s : ℝ) (hs : (B.start i:ℝ) + B.lam < s) : B.z i s = 1 :=
    read_one ((le_div_iff₀ h.lam).mpr (by linarith))
  exact (lt_mem_nhds hr).mono fun s hu => (he s hu).trans (he y hr).symm

namespace Circuit
variable {X : Type} [Fintype X] {C : Circuit X} {on : X → Bool} {w δ : ℚ}
    {β : ℝ} {t : ℕ} {i : Fin C.n}

def openInput (C : Circuit X) (t : ℕ) (i : Fin C.n) :=
  C.group i = C.inp ∧ t ≡ slot i.succ [MOD period C.n]

structure Aligned (C : Circuit X) (on : X → Bool) (w δ : ℚ) (β : ℝ) (t : ℕ) (y : ℝ) : Prop where
  active : read (-y) = full C.n t
  fixed : ∀ i, ¬ C.openInput t i →
    (C.layout.board w δ).z i y = mask (C.state on w β) t i

namespace Setting
variable (h : C.Setting on) (hp : C.layout.Room w δ)
    (hq : β ∈ Set.Icc 0 ((δ:ℝ)/20))
include h hp hq

theorem strict_gate (hi : ¬ C.openInput t i) :
    let B := C.layout.board w δ
    let y := C.schedule on w δ β t
    y < (B.start i:ℝ) ∨ (B.start i:ℝ) + B.lam < y := by
  have hg := h.pattern hp hq
  dsimp only
  by_cases he : ∃ j : Fin C.n, t ≡ slot j.succ [MOD period C.n]
  · obtain ⟨j,hj⟩ := he
    rcases lt_trichotomy i j with hl|rfl|hr
    · exact .inl (hp.higher hl (hg.near hj))
    · have hh := h.unchanged (show C.group i ≠ C.inp from fun he => hi ⟨he,hj⟩) (ratio hp hq)
      rw [h.own hp hq i hj,show (C.layout.board w δ).lam = w from rfl]
      split at hh
      · exact .inr (by linarith [hp.real,mul_le_mul_of_nonneg_left hh hp.real.le])
      exact .inl (by linarith [hp.real,mul_le_mul_of_nonneg_left hh hp.real.le])
    exact .inr (hp.lower_full hr (hg.near hj))
  push Not at he
  have hs : C.schedule on w δ β t < 7 := by
    by_cases ht : t ≡ 0 [MOD period C.n]
    · have hv : C.schedule on w δ β t = -1 - (δ:ℝ) - β := hg.marker ht
      linarith [hq.1,hp.lower]
    exact (hg.elsewhere ht he).2
  exact .inl (by linarith [hg.okay.start_pos i])

theorem strict_active (t) :
    ∀ᶠ s in 𝓝 (C.schedule on w δ β t), read (-s) = full C.n t := by
  have hg := h.pattern hp hq
  rw [full]
  split
  next he =>
    have hs : C.schedule on w δ β t = -1 - (δ:ℝ) - β := hg.marker he
    have ht : C.schedule on w δ β t < -1 := by linarith [hq.1,hp.lower]
    filter_upwards [gt_mem_nhds ht] with s hs
    exact read_one (by linarith)
  next he =>
    have ht : 0 < C.schedule on w δ β t := (hg.range he).1
    filter_upwards [lt_mem_nhds ht] with s hs
    exact read_zero (by linarith)

theorem robust (t) :
    ∀ᶠ s in 𝓝 (C.schedule on w δ β t), C.Aligned on w δ β t s := by
  have hg := h.pattern hp hq
  have hv (i) : ∀ᶠ s in 𝓝 (C.schedule on w δ β t), ¬ C.openInput t i →
      (C.layout.board w δ).z i s = mask (C.state on w β) t i := by
    by_cases hi : C.openInput t i
    · exact Eventually.of_forall fun _ hn => (hn hi).elim
    filter_upwards [hg.okay.strict_cut (h.strict_gate hp hq hi)] with s hs _
    exact hs.trans (congrFun (congrFun hg.gates t) i)
  filter_upwards [h.strict_active hp hq t,eventually_all.mpr hv] with s hs he
  exact ⟨hs,he⟩

end Setting
end Circuit
end Competing.Calendar
