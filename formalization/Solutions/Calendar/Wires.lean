module
public import Solutions.Calendar.Activation

/-! Each physical sender has an array indexed by destination and
marker change. Destination zero on the same marker is the return
wire from the fire gate. Zero entries need no physical lag. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
namespace Competing.Calendar
variable {n : ℕ}

abbrev Port (n : ℕ) := Label n × Bool
def wire (i : Fin n) (u : Port n) := edge u.2 i.succ u.1
def pads (n) := univ.image (extra (n := n))

theorem pad_count (n) : (pads n).card = reserves n := by
  rw [pads,card_image_of_injective _ (extra_inj n),card_univ,Fintype.card_fin]

theorem pad_pos (n) : 0 < (reserves n : ℚ) := by unfold reserves; positivity

theorem ports_le (n) : Fintype.card (Port n) ≤ reserves n := by
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,reserves]
  nlinarith [Nat.le_mul_self n]

theorem wire_unique {i j : Fin n} {u v : Port n} (h : i.succ ≠ u.1)
    (he : wire i u = wire j v) : i = j ∧ u = v := by
  have h1 := congrArg ticks he
  simp only [wire,edge_ticks] at h1
  obtain ⟨ha,hb,hc⟩ := routed h (show _ ≡ lag v.2 j.succ v.1 [MOD period n] from congrArg (· % period n) h1)
  exact ⟨Fin.succ_injective _ ha,Prod.ext hb hc⟩

theorem wire_avoids (i : Fin n) (u) : wire i u ∉ pads n := by
  intro h
  obtain ⟨j,_,hj⟩ := mem_image.mp h
  have hh := congrArg ticks hj.symm
  rw [wire,edge_ticks,extra_ticks] at hh
  exact not_spare i.succ u.1 u.2 j (congrArg (· % half n) hh)

abbrev Network (n : ℕ) := Fin n → Port n → ℚ

namespace Network
variable (W : Network n)

def direct (i) (k : Step n) :=
  ∑ u, if wire i u = k then W i u else 0

def amount (i) := ∑ u, |W i u|
def share (i) := -(∑ u, W i u) / reserves n
def slope (i) (k : Step n) :=
  direct W i k + if k ∈ pads n then share W i else 0

structure Valid : Prop where
  noLoop : ∀ i u, i.succ = u.1 → W i u = 0
  bound : ∀ i u, |W i u| ≤ 1/4

theorem pad_sum (x : ℚ) : (∑ k : Step n, if k ∈ pads n then x else 0) = reserves n*x := by
  rw [sum_ite_mem,univ_inter,sum_const,pad_count,nsmul_eq_mul]

theorem zero (i : Fin n) : ∑ k, slope W i k = 0 := by
  simp only [slope,direct]
  rw [sum_add_distrib,sum_comm,pad_sum]
  simp only [sum_ite_eq,mem_univ,↓reduceIte,share]
  rw [mul_div_cancel₀ _ (pad_pos n).ne',add_neg_cancel]

theorem budget (i : Fin n) : ∑ k, |slope W i k| ≤ 2 * amount W i := by
  have ha : ∑ k, |direct W i k| ≤ amount W i := by
    calc
      _ ≤ ∑ k, ∑ u, |if wire i u = k then W i u else 0| :=
        sum_le_sum fun k _ => abs_sum_le_sum_abs _ _
      _ = _ := by
        rw [sum_comm];simp [apply_ite abs,amount]
  have hb : ∑ k : Step n, |if k ∈ pads n then share W i else 0| ≤ amount W i := by
    simp only [apply_ite abs,abs_zero]
    rw [pad_sum,share,abs_div,abs_neg,abs_of_pos (pad_pos n),
      mul_div_cancel₀ _ (pad_pos n).ne']
    exact abs_sum_le_sum_abs _ _
  refine (sum_le_sum fun k _ => abs_add_le (direct W i k)
    (if k ∈ pads n then share W i else 0)).trans ?_
  rw [sum_add_distrib]
  linarith

theorem pad {k : Step n} (hk : k ∈ pads n) (i : Fin n) :
    slope W i k = share W i := by
  have h (u : Port n) : wire i u ≠ k := fun he => wire_avoids i u (he.symm ▸ hk)
  simp [slope,direct,h,hk]

theorem value {i : Fin n} {u : Port n} (h : i.succ ≠ u.1) :
    slope W i (wire i u) = W i u := by
  rw [slope,ite_eq_right (wire_avoids i u),add_zero,direct,sum_eq_single u]
  · simp
  · intro v _ hv
    exact ite_eq_right fun he => hv (wire_unique h he.symm).2.symm
  simp

theorem elsewhere {i : Fin n} {j : Fin n} {u : Port n} (h : i.succ ≠ u.1) (hne : i ≠ j) :
    slope W j (wire i u) = 0 := by
  rw [slope,ite_eq_right (wire_avoids i u),add_zero,direct]
  exact sum_eq_zero fun v _ => ite_eq_right fun he => hne (wire_unique h he.symm).1

variable {W}
namespace Valid
variable (h : Valid W)
include h

theorem amount_le (i) : amount W i ≤ (reserves n : ℚ) * (1/4) := by
  have ht := sum_le_sum (s := univ) fun u _ => h.bound i u
  rw [sum_const,nsmul_eq_mul,card_univ] at ht
  exact ht.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast ports_le n) (by norm_num))

theorem share_le (i) : |share W i| ≤ 1/4 := by
  rw [share,abs_div,abs_neg,abs_of_pos (pad_pos n),div_le_iff₀ (pad_pos n),mul_comm]
  exact (abs_sum_le_sum_abs _ _).trans (h.amount_le i)

theorem support (i) (k) (hs : slope W i k ≠ 0) :
    k ∈ pads n ∨ ∃ u, i.succ ≠ u.1 ∧ wire i u = k ∧ W i u ≠ 0 := by
  by_cases hp : k ∈ pads n
  · exact Or.inl hp
  right
  by_contra! he
  apply hs
  rw [slope,ite_eq_right hp,add_zero,direct]
  refine sum_eq_zero fun u _ => ?_
  split
  next hu =>
    by_cases h1 : i.succ = u.1
    · exact h.noLoop i u h1
    exact he u h1 hu
  rfl

theorem small (i k) : |slope W i k| ≤ 1/4 := by
  by_cases hz : slope W i k = 0
  · rw [hz];norm_num
  rcases h.support _ _ hz with hp|⟨u,hu,rfl,_⟩
  · rw [pad W hp];exact h.share_le i
  rw [value W hu]
  exact h.bound i u

end Valid
end Network
end Competing.Calendar
