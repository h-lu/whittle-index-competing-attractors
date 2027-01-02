module
public import Solutions.Signal.Path

/-! An exact response on a full single-marker history. The marker condition uses the empirical capacity of both lower controllers. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing

open Memory Memory.Node Colony
open Empirical Calibration
namespace Signal
variable {m p n : ℕ} {P : Plan m p} {A : Hardware m p}
variable {v : V (size m p)} {b : Budget} {t : ℕ}

open Calendar Mass
variable {B : Board n} {ε : ℚ} {θ : Trim n} {w : Bool → Fin n → ℚ} {a : Bool}
local notation "nn" => 2*n
local notation "L" => period n
local notation "H" => B.apparatus ε θ
local notation "Q" => B.table.make ε θ
local notation "D" => Node (2*n) (memory n)
local notation "Vn" => V (size (2*n) (memory n))

variable {e : ℕ → V (size (2*n) (memory n))} {l T : ℕ} {η : ℝ}

variable {x : ℕ → Space n} {q : ℝ} {i : Fin n} {k : Step n}
local notation "Y" => Hardware.y H q ∘ x
local notation "s₀" => Hardware.measured H ∘ x
local notation "Z" => inputs B ε θ q x
local notation "X" => readings B ε θ q x

def flagDay (n t : ℕ) : ℝ := if t % period n = 0 then 1 else 0

def Full (A : Hardware (2*n) (memory n)) (q : ℝ) (x : ℕ → Space n) (t : ℕ) :=
  if t % period n = 0 then A.capacity (x t) ≤ -A.y q (x t) else 0 ≤ A.y q (x t)

def changeC (B : Board n) (e : ℕ → Space n) (t : ℕ) (k : Step n) : ℝ :=
  if t % period n = 0 then (B.line (c1 (2*n)) k:ℝ) * widths (e t) (c1 (2*n)) +
        (B.line (c2 (2*n)) k:ℝ) * widths (e t) (c2 (2*n)) else 0

theorem fill {w : Ctrl m → ℝ} (g : Ctrl m → ℝ) {u : ℝ}
    (h : 0 ≤ w (c2 m)) (hf : w (c1 m)+w (c2 m) ≤ u) :
    signalC w g u = w (c1 m)*g (c1 m)+w (c2 m)*g (c2 m) := by
  rw [signalC,clip,clip,min_eq_left ((by linarith : w (c1 m) ≤ u).trans (le_max_left ..)),
    min_eq_left ((by linarith : w (c2 m) ≤ u-w (c1 m)).trans (le_max_left ..))]

theorem empty {w : Ctrl m → ℝ} (g : Ctrl m → ℝ) {u : ℝ}
    (h : ∀ j, 0 ≤ w j) (hf : u ≤ 0) : signalC w g u = 0 := by
  rw [signalC,clip,clip,max_eq_right hf,max_eq_right (sub_nonpos.mpr (hf.trans (h _))),
    min_eq_right (h _),min_eq_right (h _),zero_mul,zero_mul,add_zero]

namespace Path
variable (h : Path B ε θ q x e)
include h

theorem first (ht : 0 < t) (hf : Full H q x t) (k : Step n) :
    signalC ((s₀) t) (B.R k) (-(Y) t) =
      B.φ k (flagDay n t) + changeC B e t k/(ε:ℝ) := by
  rw [Full] at hf
  rw [← B.first,flagDay,changeC]
  by_cases hm : t%L = 0
  · rw [ite_eq_left hm] at hf
    rw [ite_eq_left hm,ite_eq_left hm,fill (u := -(Y) t) _ (h.nonneg t _) hf,
      fill _ (by norm_num [Board.w,B.width₁,B.width₂]) (by norm_num [Board.w,B.width₁,B.width₂]),
      h.measured ht,h.measured ht]
    unfold Board.R;ring
  rw [ite_eq_right hm] at hf
  have hp : ∀ j, 0 ≤ B.w j := fun j => Rat.cast_nonneg.mpr (h.built.valid.fits.widths j).le
  rw [ite_eq_right hm,ite_eq_right hm,empty (u := -(Y) t) _ (h.nonneg t) (neg_nonpos.mpr hf),empty _ hp le_rfl,
    zero_div,add_zero]

theorem response (ht : 0 < t) (hf : Full H q x t) (k : Step n) :
    (H).responseAt k q (x t) = B.φ k (flagDay n t) +
      (B.lam:ℝ) * (∑ i, X t i * B.W.slope i k) + changeC B e t k/(ε:ℝ) := by
  have hg : (H).g k = B.R k := funext fun i => congrArg Rat.cast (h.admissible.line_eq i k)
  rw [Hardware.responseAt,hg]
  change signalC ((s₀) t) _ (-(Y) t) + _ = _
  rw [h.first ht hf,B.second,add_right_comm,mul_sum]
  simp only [readings,← h.built.valid.measured,mul_assoc]

theorem filtered_eq (t : ℕ) (j : Fin n) :
    filtered B ε θ e j t =
      scan (2*n) (memory n) (h.built.legal.noise e t) +
        (∑ k : Step n, changeC B e (back t k) k) - Memory.tail (widths (e t)) (gate j) := by
  rw [filtered,h.noise,now_eq (h.mass t)]
  have he (k : Step n) : pair (e (back t k)) (past B ε θ (back t k) k) =
      scan (2*n) (memory n) ((h.built.legal.Q.forward^ticks k) (e (back t k))) +
        changeC B e (back t k) k := by
    exact past_eq h.admissible (h.mass _) _ k
  simp only [back] at *
  simp only [he,sum_add_distrib]
  ring

theorem delay (ht : Calendar.span n < t) (hf : ∀ k : Step n, Full H q x (back t k)) :
    (Y) t = (B.δ:ℝ) - (H).β q + (∑ k, B.φ k (flagDay n (back t k))) +
      B.lam * B.emitted X t +
      (scan (2*n) (memory n) (h.built.legal.noise e t) +
        ∑ k : Step n, changeC B e (back t k) k)/(ε:ℝ) := by
  have hs : memory n+2 ≤ t := by rw [span_eq] at ht;omega
  rw [comp_apply,h.built.legal.measured_delay (e := e) (v := 0)
    h.built.balanced hs h.simplex (fun u _ _ => h.evolve u),h.built.offset]
  have he (k : Step n) := h.response (by have := back_bounds t k ht.le;omega : 0 < back t k)
    (hf k) k
  change _ + (∑ k : Step n, (H).responseAt k q (x (back t k))) + _ / (ε:ℝ) = _
  simp only [he,sum_add_distrib,← mul_sum,← sum_div,Board.emitted]
  ring

theorem input (ht : Calendar.span n < t) (hf : ∀ k : Step n, Full H q x (back t k))
    (j : Fin n) :
    Z t j =
      ((B.δ:ℝ) - (H).β q + (∑ k, B.φ k (flagDay n (back t k))) - B.start j)/B.lam +
      B.emitted X t + filtered B ε θ e j t / ((ε:ℝ)*B.lam) := by
  change ((Y) t - Memory.tail ((s₀) t) (gate j))/B.lam = _
  rw [h.delay ht hf,h.tail ((Calendar.span_pos n).trans ht),h.filtered_eq]
  have hp : 0 < (ε:ℝ) := h.built.legal.eps_real
  field_simp [h.built.valid.lam.ne',hp.ne']
  ring

end Path

end Signal
end Competing
