module
public import Solutions.Background.Column

/-! Telescoping the reference iterates removes every delayed mean
contribution, with the actual action date for each word age. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing

open Memory Memory.Node Colony
namespace Background
variable {m p N K t u : ℕ} {P : Plan m p}

def time (k : Age p) := p+2-(k.val+1)

def adjustment (P : Plan m p) (a : Choices m p) (z : Data m p) (k : Age p) :=
  let x := path P a z (time k)
  (changeAt P k (a (time k) x) x : ℝ)

def read (P : Plan m p) (a : Choices m p) (z : Data m p) :=
  (readTest (path P a z (p+2)):ℝ) - ∑ k, adjustment P a z k

def residual (P : Plan m p) (a : Choices m p) (z : Data m p) :=
  read P a z - bit (z (p+1)).2

variable (h : P.Admissible)

def average (a : Choices m p) (k : ℕ) :=
  (column h (p+2)).E fun z => (P.device.iterate k readTest (path P a z (p+2-k)):ℝ)

theorem subtract (a : Choices m p) (k : Age p) :
    (column h (p+2)).E (fun z => adjustment P a z k) =
    average h a k.val - average h a (k.val+1) := by
  have hv := k.isLt
  have he := conditional h a (P.device.iterate k.val readTest)
    (show p+2-(k.val+1) < p+2 by omega)
  rw [show p+2-(k.val+1)+1 = p+2-k.val by omega] at he
  rw [average,average,he]
  simp only [response h,Rat.cast_add,Chance.add,adjustment,time,add_sub_cancel_left]

theorem start (a : Choices m p) :
    average h a (p+1) = (P.device.station readTest:ℝ) := by
  rw [average,show p+2-(p+1)=1 by omega,
    conditional h a (P.device.iterate (p+1) readTest) (by omega : 0 < p+2)]
  simp only [init,Chance.const]
  have ht := h.legal.iterate_eq readTest (pool false)
  unfold Hardware.iterate at ht
  rw [Function.iterate_succ_apply'] at ht
  rw [← ht];rfl

theorem centered (a : Choices m p) :
    (column h (p+2)).E (read P a) = (P.device.station readTest:ℝ) := by
  have hh := sum_range_sub' (average h a) (p+1)
  rw [Finset.sum_range] at hh
  unfold read
  rw [Chance.sub,Chance.sum]
  simp only [subtract h]
  rw [hh,start,average]
  change _ - ((column h (p+2)).E (fun z => (readTest (path P a z (p+2)):ℝ)) - _) = _
  ring

theorem coin_mean : Colony.coin.E bit = 1/2 := by rw [Colony.fair];norm_num [bit]
theorem draw_mean : (source h).E (fun e => bit e.2) = 1/2 := by
  rw [source,Chance.E_bind];simp only [Chance.E_map,coin_mean,Chance.const]

theorem mean (a : Choices m p) :
    (column h (p+2)).E (residual P a) = (P.device.station readTest:ℝ) - 1/2 := by
  unfold residual
  rw [Chance.sub,centered,column,Chance.step]
  simp only [update_self,draw_mean,Chance.const]

end Background
end Competing
