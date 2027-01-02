module
public import Solutions.Background.Tests

/-! One simultaneous exceptional set on a finite horizon. No decisions
are conditioned on this event. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing

open Memory Memory.Node Colony
namespace Background
variable {m p N K t u : ℕ} {P : Plan m p}

open Real
variable (h : P.Admissible) {η : ℝ}

include h in
theorem mass_pos (hn : 0 < N) : 0 < mass P N :=
  mul_pos (Rat.cast_pos.mpr h.eps) (Nat.cast_pos.mpr hn)

theorem controller (j : Ctrl m) :
    (source h).E (fun e => Chance.ind (e.1.dest = some (ctrl j))) =
      (P.ε:ℝ)*P.width j := by
  rw [dest_law h (fun d => Chance.ind (d = some (ctrl j)))]
  change (reset h).pm (some (ctrl j)) = _
  rw [reset,Chance.pm_weights,wgt,P.device.reset_ctrl,Rat.cast_mul];rfl

theorem amount (ha : η ∈ Set.Icc (0:ℝ) 1) (N : ℕ) :
    (day h N).pr (fun z => ¬clean P η z) ≤ ((m:ℝ)+3)*errorBound P N η := by
  have he (j : Ctrl m) : (day h N).pr (fun z => η*mass P N ≤
      |(∑ i, Chance.ind ((z i).1.dest = some (ctrl j))) - mass P N*P.width j|) ≤ errorBound P N η := by
    let f := fun e : Draw m p => Chance.ind (e.1.dest = some (ctrl j))
    have hv : (source h).pr (fun e => f e ≠ 0) ≤ limit p * P.ε := by
      refine (Chance.incl _ (q := fun e => e.1.dest ≠ none)
        (fun e he hn => he (by simp [f,hn]))).trans ?_
      rw [reset_rate]
      exact mul_le_mul_of_nonneg_right (by unfold limit;linarith [(Nat.cast_nonneg (α := ℝ) p)])
        (Rat.cast_nonneg.mpr h.eps.le)
    have hh := Chance.rare (fun _ : Fin N => source h) (fun _ => f) (one p) (one p)
      (Rat.cast_pos.mpr h.eps) ha
      (fun _ z => by rw [abs_of_nonneg (Chance.ind₀ _)];exact (Chance.ind₁ _).trans (one p)) (fun _ => hv)
    simp only [f,Fintype.card_fin,sum_sub_distrib,sum_const,controller,nsmul_eq_mul,card_univ,
      mul_assoc η,show (N:ℝ)*(P.ε* (P.width j:ℝ)) = mass P N * (P.width j:ℝ) by unfold mass;ring] at hh
    exact hh
  have hu : (m:ℝ)+3 = ((univ : Finset (Ctrl m)).card : ℝ) := by simp [Ctrl]
  rw [hu]
  refine Chance.all_le _ _ _ ?_ (fun j _ => he j)
  intro z hn
  by_contra! hv
  exact hn (fun j => (hv j (mem_univ _)).le)

def Sound (P : Plan m p) (η : ℝ) (z : Film m p N) (s : ℕ) :=
  clean P η (z (s+p+1)) ∧ ready P η (Chance.shift s z)

theorem seen (P : Plan m p) (η : ℝ) :
    Chance.past (p+2) (fun z : Film m p N => ready P η z) := by
  intro u v he
  have hh (a : Choices m p) (i : Fin N) (t) (ht : t ≤ p+2) :
      path P a (transpose u i) t = path P a (transpose v i) t :=
    past P a t fun j hj => congrFun (he j (by omega)) i
  have hr (a : Choices m p) (i : Fin N) :
      residual P a (transpose u i) = residual P a (transpose v i) := by
    rw [residual,residual,read,read,hh _ _ _ le_rfl,
      show transpose u i (p+1) = _ from congrFun (he (p+1) (by omega)) i]
    congr 1
    exact congrArg _ (sum_congr rfl fun k _ => by
      simp only [adjustment,hh a i (time k) (Nat.sub_le _ _)])
  simp only [ready,hr]

def loss (m p N : ℕ) := (m:ℝ)+3 + ((N:ℝ)+1)^((m+3)*(p+2))

def Good (P : Plan m p) (η : ℝ) (T : ℕ) (z : Film m p N) :=
  ∀ s, s+(p+2) ≤ T → Sound P η z s

theorem fail (hb : ∀ i k, |P.line i k| ≤ 1/4) (ha : η ∈ Set.Icc (0:ℝ) 1) (N T : ℕ) :
    (reel h N T).pr (fun z => ¬Good P η T z) ≤
      T * (loss m p N * errorBound P N η) := by
  rw [← show ((range T).card:ℝ) = T by simp]
  refine Chance.all_le _ _ (fun s z => s+(p+2) ≤ T ∧ ¬Sound P η z s) ?_ ?_
  · intro z hz
    unfold Good at hz
    push Not at hz
    obtain ⟨s,hs,hs'⟩ := hz
    exact ⟨s,mem_range.mpr (by omega),hs,hs'⟩
  intro s hs
  by_cases ht : s+(p+2) ≤ T
  · have hc : (reel h N T).pr (fun z => ¬clean P η (z (s+p+1))) ≤ ((m:ℝ)+3)*errorBound P N η :=
      (coordinate (day h N) (fun _ => blank m p) (fun x => Chance.ind (¬clean P η x))
        (by omega : s+p+1 < T)).trans_le (amount h ha N)
    have hr := Chance.window (day h N) (fun _ => blank m p)
      ((seen (N := N) P η).comp fun b => Chance.ind (¬b)) ht
    rw [loss,add_mul]
    exact (Chance.cover _ fun z hv => not_and_or.mp hv.2).trans (add_le_add hc
      (hr.trans_le (union h hb ha N)))
  rw [Chance.never _ _ (fun _ hv => ht hv.1)]
  unfold loss errorBound
  positivity

end Background
end Competing
