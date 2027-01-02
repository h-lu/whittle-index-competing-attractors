module
public import Solutions.Attempt.Order

/-! An extremal total service pins every labelled decision. Both histories then issue the same sampled controller bits. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing

open Memory Memory.Node Colony
open Background Noise
namespace Attempt
variable {m p N K t u : ℕ} {P : Plan m p}

variable {a b s j l d : ℕ} {init : Bool} {R Q : ℕ → Prop} {x : Row m p N} {z w : Film m p N}

theorem pin {act : Fin N → Bool} {i : Fin N} (hm : 0 < Background.mass P N)
    (hs : Calendar.Island.side init (cap P x) (service P x act) = 0) (hi : lane (x i)) :
    act i = init := by
  have hi' := (cohort_iff ..).mpr hi
  let C := (cohort x).filter (fun j => act j)
  cases init
  · change (C.card:ℝ) / Background.mass P N = 0 at hs
    have he : C.card = 0 := by exact_mod_cast (div_eq_zero_iff.mp hs).resolve_right hm.ne'
    apply Bool.eq_false_iff.mpr
    intro ha
    exact (card_pos.mpr ⟨i,mem_filter.mpr ⟨hi',ha⟩⟩ : 0 < C.card).ne' he
  change ((cohort x).card:ℝ) / Background.mass P N - (C.card:ℝ) / Background.mass P N = 0 at hs
  have he : (cohort x).card = C.card := by
    exact_mod_cast (div_left_inj₀ hm.ne').mp (sub_eq_zero.mp hs)
  have hh : C = cohort x := eq_of_subset_of_card_le (filter_subset ..) he.le
  exact (mem_filter.mp (show i ∈ C from hh.symm ▸ hi')).2

open Calendar Island
variable {n T : ℕ} {B : Board n} {ε : ℚ} {θ : Trim n} {κ η r : ℝ}
local notation "A" => B.table.make ε θ
local notation "D" => (B.δ:ℝ)
local notation "W" => raw n D ε N
local notation "R₀" => Colony.residue n d

variable {e : Film (2*n) (memory n) N}
local notation "X" => probe A d a init K e
local notation "Y" => probe A d b init K e
local notation "π₁" => policy (m := 2*n) (p := memory n) (N := N) R₀ a init K
local notation "π₂" => policy (m := 2*n) (p := memory n) (N := N) R₀ b init K

theorem snapped (h : Fit B ε θ N K η) (ha : warm n ≤ a) (hab : a ≤ b)
    (ht : b ≤ t) (hr : R₀ t) (hv : (Island.sample A d a init K e).v t = 0) :
    ∀ i, lane (X t i) → π₁ t (X t) i = π₂ t (Y t) i := by
  intro i hi
  have he : π₁ t (X t) i = init := pin h.mass hv hi
  have hp := early ha
  have hc : Common (X t) (Y t) := common (by omega) (fun _ => rfl)
  have hs := isolated h.built d
  cases init
  · have ho := (ordered (z := e) (K := K) (init := false) (a := b) (b := a)
      hs (by omega) (fun _ => hab) (by simp) hr).2 i ((hc.lane_eq _).mp hi)
    exact he.trans (Bool.eq_false_iff.mpr (fun hm => Bool.false_ne_true (he.symm.trans (ho hm)))).symm
  have ho := (ordered (z := e) (K := K) (init := true) (a := a) (b := b)
    hs (by omega) (by simp) (fun _ => hab) hr).2 i hi
  exact he.trans (ho he).symm

theorem equal_high (ht : memory n + 2 ≤ t) (hr : R₀ t)
    (he : ∀ u, Parent n t u → ∀ i, lane (X u i) → π₁ u (X u) i = π₂ u (Y u) i) :
    (high (X t)).card = (high (Y t)).card := by
  have hh (k : Step n) (u) (hu : u+(k.val+1) = t) (i j) (hi : X u i = ctrl j) :
      issue A (e u i) j (π₁ u (X u) i) k = issue A (e u i) j (π₂ u (Y u) i) k := by
    have := k.isLt
    have hc : Common (X u) (Y u) := common (by omega) (fun _ => rfl)
    have hj := (hc i j).mp hi
    by_cases hf : R₀ u ∧ lane (X u i)
    · by_cases hk : k ∈ samples n
      · have hq : Parent n t u :=
          ⟨by omega,by have h' := (sample_iff.mp hk).2;unfold ticks at h';change _ ≤ blockLen n at h';omega,
           hf.1.trans hr.symm⟩
        rw [he u hq i hf.2]
      have hl : (A).line j k = 0 :=
        (control_lag B j ((lane_ctrl (p := memory n) j).mp (hi ▸ hf.2)) k
          (aligned hf.1 (by rw [hu];exact hr))).trans (ite_eq_right hk)
      rw [same A _ hl]
    have hf' : ¬(R₀ u ∧ lane (Y u i)) := fun q => hf ⟨q.1,(hc.lane_eq i).mpr q.2⟩
    rw [policy,policy,ite_eq_right hf,ite_eq_right hf',hi,hj]
  apply le_antisymm
  · apply ordered_count ht (fun _ _ _ _ => rfl) (fun _ => rfl)
    intro k u hu U V i j hi
    have := k.isLt
    have hc : Common (X u) (Y u) := common (by omega) (fun _ => rfl)
    exact fun h => (hh k u hu i j ((hc i j).mpr hi)).symm.trans h
  apply ordered_count ht (fun _ _ _ _ => rfl) (fun _ => rfl)
  intro k u hu U V i j hi
  exact fun h => (hh k u hu i j hi).trans h

theorem relock (h : Fit B ε θ N K η) (ha : warm n ≤ a) (hab : a ≤ b)
    (hs : b ≤ s) (_ht : s ≤ t) (hr : R₀ t)
    (hv : pause n d s t (Island.sample A d a init K e)) :
    (high (X t)).card = (high (Y t)).card := by
  obtain ⟨j,hj,hjt,hv⟩ := hv
  have hp := early ha
  clear _ht
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    apply equal_high (by omega) hr
    intro u hu i hi
    have hs' := hu.near
    have hl := hu.lt
    have hu' : R₀ u := hu.same.trans hr
    by_cases hv' : u < j
    · exact snapped h ha hab (by omega) hu' (hv u (by omega) hv' hu') i hi
    have hc : Common (X u) (Y u) := common (by omega) (fun _ => rfl)
    rw [policy,policy,ite_eq_left (And.intro hu' hi),
      ite_eq_left (And.intro hu' ((hc.lane_eq _).mp hi)),
      ite_eq_right (by omega : ¬u < a),ite_eq_right (by omega : ¬u < b)]
    exact hc.same hi (ih u hl hu' (by omega))

theorem renewed (h : Fit B ε θ N K η) (ha : warm n ≤ a) (hab : a ≤ b)
    (hs : b ≤ s) (_ht : s ≤ t) (hr : R₀ t)
    (hv : pause n d s t (Island.sample A d a init K e))
    (hh : Noise.boundary init K (X t)) (hu : t < b+l) :
    Noise.alarm A R₀ b (b+l) init K e := by
  have hp := early ha
  have hc : Common (X t) (Y t) := common (by omega) (fun _ => rfl)
  refine ⟨t,by omega,hu,hr,show Noise.boundary init K (Y t) from ?_⟩
  unfold Noise.boundary rise fall at *
  rwa [← relock h ha hab hs _ht hr hv,← hc.labels]

end Attempt
end Competing
