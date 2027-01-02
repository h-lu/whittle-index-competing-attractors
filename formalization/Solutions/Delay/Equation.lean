module
public import Solutions.Delay.Reading

/-! The delay identity, both with measured masses and innovations and
for the unperturbed Whittle trajectory from an arbitrary initial law.
The Lean word length is p+1. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
namespace Competing.Memory.Hardware
variable {m p : ℕ} (A : Hardware m p)

def β (q : ℝ) := (q-1/2)/A.ε

def delayed (v y : ℕ → ℝ) (t : ℕ) :=
  ∑ k : Age p, (A.φ k (v (t-(k.val+1))) + A.ψ k (y (t-(k.val+1))))

def allocation (q : ℝ) (x : V (size m p)) :=
  (usage q x (c1 m) + usage q x (c2 m))/A.ε

def capacity (x : V (size m p)) := A.measured x (c1 m) + A.measured x (c2 m)

namespace Legal
variable {A} (h : A.Legal) {t : ℕ} {b : Age p → ℚ} {q : ℝ}
  {x e : ℕ → V (size m p)} {z : V (size m p)} {a : ℕ → Ctrl m → ℝ}
  {v : QVec (size m p)}
include h

theorem active (hx : Competing.simplex z) :
    A.allocation q z = clip (A.capacity z) (-A.y q z) := by
  rw [allocation,active_C q hx,div_eq_iff h.eps_real.ne',mul_comm,clip_scale h.eps_real,
    mul_neg,h.cutoff,neg_sub,capacity,mul_add,← congrFun (h.measure (x := z)),
    ← congrFun (h.measure (x := z))]

theorem delayed_signal (hb : A.Balanced b) (ht : p+2 ≤ t)
    (hx : Competing.simplex (x (t-(p+2))))
    (hs : ∀ u, t-(p+2) ≤ u → u < t →
      x (u+1) = h.Q.forward (x u) + A.impact 0 (a u) + e (u+1)) (q : ℝ) :
    A.y q (x t) = (A.offset b:ℝ) - A.β q + A.echo a t / A.ε + scan m p (h.noise e t)/A.ε := by
  rw [y,h.lift ht hx hs,map_add,map_add,scan_history,scan_eq,h.center_real hb,β]
  field_simp [h.eps_real.ne']
  ring

theorem measured_delay (hb : A.Balanced b) (ht : p+2 ≤ t)
    (hx : ∀ u, Competing.simplex (x u))
    (hs : ∀ u, t-(p+2) ≤ u → u < t → x (u+1) = (A.arm v).real.fluid q (x u) + e (u+1)) :
    A.y q (x t) = (A.offset b:ℝ) - A.β q +
      (∑ k : Age p, A.responseAt k q (x (t-(k.val+1)))) + scan m p (h.noise e t)/A.ε := by
  have hh := h.delayed_signal (a := usage q ∘ x) (e := e) hb ht (hx _)
    (fun u hu hl => by rw [hs u hu hl,h.fluid];rfl) q
  rw [hh,echo,sum_div]
  congr 2
  exact sum_congr rfl fun k _ =>
    (congrArg (· / (A.ε:ℝ)) (h.read_usage q (hx _) k)).trans
      (mul_div_cancel_left₀ _ h.eps_real.ne')

theorem trajectory (hb : A.Balanced b) (ht : p+3 ≤ t)
    (hx : ∀ u, Competing.simplex (x u))
    (hs : ∀ u, t-(p+3) ≤ u → u < t → x (u+1) = (A.arm v).real.fluid q (x u)) :
    A.y q (x t) = (A.offset b:ℝ) - A.β q +
      A.delayed (fun u => clip 1 (-A.y q (x u))) (A.y q ∘ x) t := by
  have hh := h.measured_delay (v := v) (q := q) (e := fun _ => 0) hb (by omega : p+2 ≤ t) hx
    (fun u hu hl => by rw [hs u (by omega) hl,add_zero])
  have hn : h.noise (fun _ => 0) t = 0 := by simp [noise]
  rw [hh,hn,map_zero,zero_div,add_zero]
  refine congrArg _ (sum_congr rfl fun k _ => ?_)
  have hk := k.isLt
  generalize hu : t-(k.val+1) = u
  obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show u ≠ 0 by omega)
  have hp : A.Preset (x (u+1)) := by
    rw [hs u (by omega) (by omega)]
    exact A.preset_fluid v _ (hx u) q
  rw [responseAt,h.measured_eq hp,h.φ_clip]
  rfl

theorem whittle (hb : A.Balanced b) (ht : p+3 ≤ t)
    (hx : Competing.simplex z) (v : QVec (size m p)) (q : ℝ) :
    let u := fun s => A.y q (((A.arm v).real.fluid q)^[s] z)
    u t = (A.offset b:ℝ) - A.β q + A.delayed (fun s => clip 1 (-u s)) u t := by
  have hd : (A.arm v).real.Stochastic := by
    refine ⟨size_pos ..,fun i a => ⟨fun j => Rat.cast_nonneg.mpr (h.step_pos ..).le,?_⟩⟩
    change ∑ j, (Mass.coeff (A.step a (num.symm i)) (num.symm j) : ℝ) = 1
    rw [← Rat.cast_sum,Mass.reindex,h.step_total,Rat.cast_one]
  exact h.trajectory (v := v) (q := q) (x := fun s => ((A.arm v).real.fluid q)^[s] z)
    hb ht (Arm.iter_simplex hd q hx) (fun u _ _ => iterate_succ_apply' ..)

end Legal
end Competing.Memory.Hardware
