module
public import Solutions.Delay.Control

/-! Finite memory on arbitrary windows, allowing innovations of the
actual state vector. The law at the start of the window can be any
simplex point. An error e t is the innovation arriving at date t. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
namespace Competing.Memory

theorem unroll {d t n : ℕ} (M : Module.End ℝ (V d)) (x y : ℕ → V d)
    (ht : n ≤ t) (h : ∀ u, t-n ≤ u → u < t → x (u+1) = M (x u) + y u) :
    x t = (M^n) (x (t-n)) + ∑ k ∈ range n, (M^k) (y (t-(k+1))) := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    have hv := ih (t := t) (by omega) (fun u ha hb => h u (by omega) (by omega))
    rw [h t (by omega) (by omega),hv,map_add,map_sum,sum_range_succ',pow_succ',
      mul_apply_eq_comp,Nat.succ_sub_succ_eq_sub]
    simp only [Nat.succ_eq_add_one,pow_succ',mul_apply_eq_comp,pow_zero,one_apply_eq_self,
      Nat.add_sub_cancel,Nat.add_sub_add_right]
    rw [add_assoc]

namespace Hardware
variable {m p t : ℕ} (A : Hardware m p)

def history (a : ℕ → Ctrl m → ℝ) (t : ℕ) :=
  ∑ k : Age p, A.impact k (a (t-(k.val+1)))

def echo (a : ℕ → Ctrl m → ℝ) (t : ℕ) :=
  ∑ k : Age p, A.reading k (a (t-(k.val+1)))

theorem scan_history (a t) : scan m p (A.history a t) = A.echo a t := by
  simp [history,echo,map_sum,scan_impact]

namespace Legal
variable {A} (h : A.Legal)

def noise (e : ℕ → V (size m p)) (t : ℕ) :=
  ∑ k ∈ range (p+2), (h.Q.forward^k) (e (t-k))

include h

theorem lift {x e : ℕ → V (size m p)} {a : ℕ → Ctrl m → ℝ} (ht : p+2 ≤ t)
    (hx : Competing.simplex (x (t-(p+2))))
    (hs : ∀ u, t-(p+2) ≤ u → u < t →
      x (u+1) = h.Q.forward (x u) + A.impact 0 (a u) + e (u+1)) :
    x t = A.π + A.history a t + h.noise e t := by
  have hv := unroll h.Q.forward x (fun u => A.impact 0 (a u) + e (u+1)) ht
    (fun u hu hl => (hs u hu hl).trans (add_assoc ..))
  rw [hv,FinChain.forward_reset h.reset_power hx]
  simp only [map_add,sum_add_distrib,noise,add_assoc]
  congr 1
  congr 1
  · rw [sum_range_succ,h.expire,add_zero,← Fin.sum_univ_eq_sum_range]
    exact sum_congr rfl fun i _ => h.carry _ i
  refine sum_congr rfl fun k hk => ?_
  rw [show t-(k+1)+1 = t-k from by rw [mem_range] at hk; omega]

theorem clean {x : ℕ → V (size m p)} {a : ℕ → Ctrl m → ℝ} (ht : p+2 ≤ t)
    (hx : Competing.simplex (x (t-(p+2))))
    (hs : ∀ u, t-(p+2) ≤ u → u < t → x (u+1) = h.Q.forward (x u) + A.impact 0 (a u)) :
    x t = A.π + A.history a t := by
  simpa [noise] using h.lift (a := a) (e := fun _ => 0) ht hx
    (fun u hu hl => (hs u hu hl).trans (add_zero _).symm)

theorem clean_read {x : ℕ → V (size m p)} {a : ℕ → Ctrl m → ℝ} (ht : p+2 ≤ t)
    (hx : Competing.simplex (x (t-(p+2))))
    (hs : ∀ u, t-(p+2) ≤ u → u < t → x (u+1) = h.Q.forward (x u) + A.impact 0 (a u))
    {b : Age p → ℚ} (hb : A.Balanced b) :
    scan m p (x t) = 1/2 + (A.ε:ℝ)*A.offset b + A.echo a t := by
  rw [h.clean ht hx hs,map_add,A.scan_history,scan_eq,h.center_real hb]

theorem identical {x y : ℕ → V (size m p)} {a b : ℕ → Ctrl m → ℝ} (ht : p+2 ≤ t)
    (hx : Competing.simplex (x (t-(p+2)))) (hy : Competing.simplex (y (t-(p+2))))
    (hs : ∀ u, t-(p+2) ≤ u → u < t → x (u+1) = h.Q.forward (x u) + A.impact 0 (a u))
    (hl : ∀ u, t-(p+2) ≤ u → u < t → y (u+1) = h.Q.forward (y u) + A.impact 0 (b u))
    (hg : ∀ u, t-(p+1) ≤ u → u < t → ∀ i, A.responsive i = true → a u i = b u i) :
    x t = y t := by
  rw [h.clean ht hx hs,h.clean ht hy hl]
  refine congrArg _ (sum_congr rfl fun k _ => sum_congr rfl fun i _ => ?_)
  by_cases hi : A.responsive i = true
  · rw [hg _ (by have := k.isLt;omega) (by omega) i hi]
  have hz : A.effect i k = 0 := by simp [effect,h.same (Bool.eq_false_iff.mpr hi)]
  have ha : array (0 : Mass (Node m p)) = 0 := by ext; simp [array,Mass.coeff]
  simp [impulse,hz,ha]

end Legal
end Hardware
end Competing.Memory
