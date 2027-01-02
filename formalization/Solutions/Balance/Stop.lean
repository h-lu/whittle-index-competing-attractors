module
public import Solutions.Innovation.After
public import Solutions.Excursion.Cost

/-! A bounded terminal time using the first detection and a fixed post-detection window. The drift estimate is for the actual labelled hard-budget process. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Filter Topology Real Function
open scoped Classical
namespace Competing
open Memory Colony Empirical
namespace Balance
variable {m p s t u T : ℕ} {P : Plan m p} {h : P.Admissible} {b : Budget}
  {x : Row m p b.N}
  {E : Film m p b.N → Prop} {τ : Film m p b.N → ℕ}
  {f g : Row m p b.N → ℝ} {K : ℝ}
local notation "ν" => reel h b.N T
local notation "X" => actual P b x
local notation "Z" => Film m p b.N
local notation "R" => Row m p b.N

open Chance

def endAt {Ω : Type} (E : Ω → Prop) (τ : Ω → ℕ) (s u : ℕ) (z : Ω) :=
  if E z then τ z + u else s

theorem bound (hh : Stop E τ s) (u : ℕ) (z) : endAt E τ s u z ≤ s+u := by
  unfold endAt
  split
  · exact Nat.add_le_add_right (hh.before _ ‹_›).le u
  omega

theorem passed (hh : Stop E τ s) (u t : ℕ) : past t (fun z => t < endAt E τ s u z) := by
  intro z w he
  have hp (v y : Z) (hy : ∀ j, j < t → v j = y j) (hv : E v) (ht : τ v + u ≤ t) :
      E y ∧ τ y = τ v :=
    (show (E v ∧ τ v = τ v) = (E y ∧ τ y = τ v) from
      hh.seen _ (hh.before _ hv) (fun j hj => hy j (by omega))) ▸ ⟨hv,rfl⟩
  have hf (v y : Z) (hy : ∀ j, j < t → v j = y j) (hv : endAt E τ s u v ≤ t) :
      endAt E τ s u y ≤ t := by
    by_cases ha : E v
    · rw [endAt,ite_eq_left ha] at hv
      obtain ⟨hy,ht⟩ := hp _ _ hy ha hv
      rwa [endAt,ite_eq_left hy,ht]
    rw [endAt,ite_eq_right ha] at hv
    by_cases hb : E y
    · have hs := hh.before _ hb
      have hu : E v ∧ τ v = τ y :=
        (show (E y ∧ τ y = τ y) = (E v ∧ τ v = τ y) from
          hh.seen _ hs (fun j hj => (hy j (by omega)).symm)) ▸ ⟨hb,rfl⟩
      exact (ha hu.1).elim
    rwa [endAt,ite_eq_right hb]
  exact propext (by simpa only [not_le] using
    (not_congr (show endAt E τ s u z ≤ t ↔ endAt E τ s u w ≤ t from
      ⟨hf z w he,hf w z (fun j hj => (he j hj).symm)⟩)))

def Drift (h : P.Admissible) (b : Budget) (f g : Row m p b.N → ℝ) :=
  ∀ y, f y - (next h y (take b.K y)).E f = g y

theorem Drift.step (hf : Drift h b f g) {σ : Film m p b.N → ℕ}
    (hs : past t (fun z => t < σ z)) (ht : t < T) :
    (ν).E (fun z => f ((X) z (min t (σ z)))) -
    (ν).E (fun z => f ((X) z (min (t+1) (σ z)))) =
    (ν).E (fun z => ind (t < σ z) * g ((X) z t)) := by
  have hv := tomorrow h (active b.K) x (G := fun z y => ind (t < σ z) * f y)
    (fun y => hs.comp fun e => ind e * f y) ht
  change (ν).E (fun z => ind (t < σ z) * f ((X) z (t+1))) =
    (ν).E (fun z => (next h ((X) z t) (take b.K ((X) z t))).E
      (fun y => ind (t < σ z) * f y)) at hv
  simp only [Chance.mul] at hv
  rw [← Chance.sub]
  calc
    _ = (ν).E (fun z => ind (t < σ z) * f ((X) z t) -
        ind (t < σ z) * f ((X) z (t+1))) := by
      apply Chance.congr
      intro z
      by_cases hz : t < σ z
      · rw [yes hz,one_mul,one_mul,min_eq_left hz.le,min_eq_left hz]
      have h := le_of_not_gt hz
      rw [no hz,zero_mul,zero_mul,min_eq_right h,min_eq_right (h.trans (Nat.le_succ _)),
        sub_self,sub_self]
    _ = _ := by
      rw [Chance.sub,hv,← Chance.sub]
      exact Chance.congr _ fun z => by rw [← mul_sub,hf _]

theorem Drift.stopped (hf : Drift h b f g) (hh : Stop E τ s) (ht : s+u ≤ T) :
    f x - (ν).E (fun z => f ((X) z (endAt E τ s u z))) =
      ∑ t ∈ range (s+u), (ν).E (fun z => ind (t < endAt E τ s u z) * g ((X) z t)) := by
  let σ := endAt E τ s u
  let B := fun t => (ν).E (fun z => f ((X) z (min t (σ z))))
  rw [sum_congr rfl (g := fun t => B t - B (t+1))
    (fun t hi => (hf.step (x := x) (passed hh u t) ((mem_range.mp hi).trans_le ht)).symm),
    sum_range_sub']
  have h0 : B 0 = f x := by
    unfold B
    simp only [zero_min,actual,Colony.start,Chance.const]
  rw [h0];congr 1
  exact Chance.congr _ fun z => by rw [min_eq_right (bound hh u z)]

theorem compare_at (_hh : Stop E τ s) (u t : ℕ) (hg : ∀ y, |g y| ≤ K) :
    |(ν).E (fun z => ind (t < endAt E τ s u z) * g ((X) z t)) -
      ind (t < s) * (ν).E (fun z => g ((X) z t))| ≤ K * (ν).pr E := by
  rw [← Chance.mul,← Chance.sub,pr,← Chance.mul]
  refine ((ν).norm _).trans ((ν).mono ?_)
  intro z
  by_cases he : E z
  · rw [yes he,mul_one,← sub_mul,abs_mul]
    have hl : |ind (t < endAt E τ s u z) - ind (t < s)| ≤ 1 := by
      unfold ind;split_ifs <;> norm_num
    exact (mul_le_of_le_one_left (abs_nonneg _) hl).trans (hg _)
  simp [endAt,he]

theorem Drift.total (hf : Drift h b f g) (hh : Stop E τ s) (ht : s+u ≤ T)
    (hg : ∀ y, |g y| ≤ K) :
    |f x - (ν).E (fun z => f ((X) z (endAt E τ s u z))) -
      ∑ t ∈ range s, (ν).E (fun z => g ((X) z t))| ≤ ((s+u:ℕ):ℝ) * (K * (ν).pr E) := by
  rw [hf.stopped hh ht]
  have he (U : ℕ → ℝ) : ∑ t ∈ range s, U t =
      ∑ t ∈ range (s+u), ind (t < s)*U t := by
    rw [sum_range_add,show (∑ i ∈ range u, ind (s+i<s)*U (s+i)) = 0 from
      sum_eq_zero fun i _ => by rw [no (by omega : ¬s+i<s),zero_mul],add_zero]
    exact sum_congr rfl fun i hi => by rw [yes (mem_range.mp hi),one_mul]
  rw [he,← sum_sub_distrib]
  exact (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun t _ =>
    compare_at (h := h) (T := T) (x := x) hh u t hg).trans_eq
      (by rw [sum_const,card_range,nsmul_eq_mul]))

end Balance
end Competing
