module
public import Solutions.Island.Probability

/-! Two-sided trials in an arbitrary pre-crossing stretch. The absolute error is uniform over the histories. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing

open Memory Memory.Node Colony Background
namespace Calendar.Island
variable {n d t s u a b j m : ℕ} {δ β η r : ℝ}

variable {P : Plan (2*n) (memory n)} {T N K : ℕ} {i : Bool}
  {z w : Film (2*n) (memory n) N}
local notation "R" => Colony.residue n d

variable {B : Board n} {ε : ℚ} {θ : Trim n}
local notation "A" => B.table.make ε θ
local notation "D" => (B.δ:ℝ)
local notation "qK" => Hardware.β (B.apparatus ε θ) ((K:ℝ)/N)

open Noise

def length (n : ℕ) (δ r : ℝ) := duration n r + duration n (δ/4)

def stall (P : Plan (2*n) (memory n)) (η : ℝ) (T K d a s b : ℕ) (i : Bool)
    (z : Film (2*n) (memory n) N) :=
  Good P η T z ∧ ¬exit n d a b (sample P d a i K z) ∧ ¬pause n d s b (sample P d a i K z)

def trial (P : Plan (2*n) (memory n)) (δ r : ℝ) (i : Bool) (s : ℕ) (j : Bool) :=
  request (N := N) P s (length n δ r) (-orient i (if j then 2*r else -(2*r))) r

structure Tiny (δ η r : ℝ) : Prop where
  pos : 0 < r
  size : 30*r ≤ δ
  error : 8*η ≤ r/2

namespace Fit
variable (h : Fit B ε θ N K η)
include h

theorem cannot (ha : warm n ≤ a) (hs : a ≤ s) (ht : b ≤ T)
    (hr : Tiny D η r) (hu : s-1 ≤ u) (hj : u+length n D r ≤ b-1)
    (hz : stall A η T K d a s b i z) (hw : stall A η T K d a s b i w)
    (he : ∀ t, t < u → z t = w t) (hf : trial A D r i u true z)
    (hg : trial A D r i u false w) : False := by
  have ha' := early ha
  have hh : a ≤ u+1 := by omega
  have hp : u+1+length n D r ≤ b := by
    have : 0 < length n D r := by
      have := block_pos n;unfold length duration;positivity
    omega
  have hl : u+1+duration n r ≤ b := by unfold length at hp;omega
  have hy (t) (h₁ : u+1 ≤ t) (h₂ : t < u+1+length n D r) :
      |(sample A d a i K w).z t - (-(2*r))| < r :=
    signed_z (Noise.request.at_time hg h₁ h₂)
  have h₁ := h.law ha ht hz.1 d i
  have h₂ := h.law ha ht hw.1 d i
  obtain ⟨t,htu,htv,hd,hzero⟩ := h₁.split h₂ hh hl hr.pos hr.error
    (fun t _ h _ => history fun l h' => he l (by omega)) (fun t h' h'' hd => by
      have hv := signed_z (v := 2*r) (K := K) (i := i) (d := d) (a := a)
        (Noise.request.at_time hf (t := t) h' (by unfold length;omega))
      exact ⟨fun hx => hz.2.1 ⟨t,by omega,by omega,hd,hx⟩,by linarith [(abs_lt.mp hv).1]⟩)
    (fun t h' h'' hd => ⟨fun hx => hw.2.1 ⟨t,by omega,by omega,hd,hx⟩,
      by linarith [(abs_lt.mp (hy t h' (by unfold length;omega))).2]⟩)
  have hv := h₂.wash (s := s) hs (by omega) (by unfold length;omega) hp hd hzero
    (fun v h₁ h₂ _ => by
      have hh := abs_lt.mp (hy v (by omega) h₂)
      rw [abs_le];constructor <;> linarith [hh.1,hh.2,hr.pos,hr.size])
  obtain ⟨k,hk,hk',hv⟩ := hv
  exact hw.2.2 ⟨k,hk,hk'.trans hp,hv⟩

theorem repeated (ha : warm n ≤ a) (hs : a ≤ s) (ht : b ≤ T) (hr : Tiny D η r)
    (hb : s+j*length n D r ≤ b) (hl : 2*fade A (r^2/4) N ≤ 1/2)
    (d : ℕ) (i : Bool) :
    (reel h.legal N T).pr (stall A η T K d a s b i) ≤
      (1-cost A N r (length n D r))^j := by
  have := early ha
  apply Chance.trials _ _ (s := s-1) (m := length n D r) (cost_le ..)
    (g := trial A D r i) (by omega)
  intro u hu hj
  refine ⟨fun _ => request.uses,fun k => ?_,
    fun _ _ => h.cannot ha hs ht hr hu (by omega)⟩
  exact obtain_request h.legal h.size (s := u) (by omega) hr.pos
    (h.tiny (by linarith [hr.pos,hr.size])) (by rw [abs_neg,orient_abs];split <;>
      rw [abs_le] <;> constructor <;> linarith [hr.pos]) hl

end Fit

end Calendar.Island
end Competing
