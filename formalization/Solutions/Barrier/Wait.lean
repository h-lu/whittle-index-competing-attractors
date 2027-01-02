module
public import Solutions.Rates.Horizon

/-! Finite and infinite mean waiting times on a positive finite chain.
The stopping set includes date zero. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Filter Topology
open scoped Classical
namespace Competing.FinChain
variable {X : Type*} [Fintype X] (Q : FinChain X) (B : X → Prop)

def delay : ℕ → X → ℝ
  | 0, _ => 0
  | n+1, x => if B x then 0 else 1 + Q.T (delay n) x

def duration (x : X) := ⨆ n, Q.delay B n x

def absorbing : Prop := (∃ y, B y) ∧ ∀ x y, 0 < Q.P x y

theorem delay_nonneg (n : ℕ) : 0 ≤ Q.delay B n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    intro x
    rw [delay]
    split
    · exact le_rfl
    exact add_nonneg zero_le_one (((map_zero Q.T).symm.le.trans (Q.mono ih)) x)

theorem delay_mono : Monotone (Q.delay B) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n with
  | zero => exact Q.delay_nonneg B _
  | succ n ih =>
    intro x
    simp only [delay]
    split
    · exact le_rfl
    exact add_le_add le_rfl (Q.mono ih x)

theorem T_drop {f : X → ℝ} {y : X} {c : ℝ} (h : f ≤ fun _ => c) (x : X) :
    Q.T f x + Q.P x y * (c - f y) ≤ c := by
  have hh : Q.P x y * (c - f y) ≤ Q.T ((fun _ => c) - f) x :=
    single_le_sum (f := fun j => Q.P x j * (c - f j))
      (fun j _ => mul_nonneg (Q.nonneg _ _) (sub_nonneg.mpr (h j))) (mem_univ y)
  rw [map_sub,Q.const,Pi.sub_apply] at hh
  linarith

theorem delay_zero {y} (hy : B y) (n : ℕ) : Q.delay B n y = 0 := by
  cases n <;> simp [delay,hy]

variable {Q B}
namespace absorbing
variable (h : Q.absorbing B)
include h

theorem bounded : ∃ C, ∀ n, Q.delay B n ≤ fun _ => C := by
  obtain ⟨y,hy⟩ := h.1
  obtain ⟨w,_,hw⟩ := exists_min_image univ (fun x => Q.P x y) ⟨y,mem_univ y⟩
  have hp := h.2 w y
  refine ⟨1/Q.P w y,fun n => ?_⟩
  induction n with
  | zero => exact fun _ => by change 0 ≤ 1/Q.P w y; positivity
  | succ n ih =>
    intro x
    have ht := Q.T_drop (y := y) ih x
    rw [Q.delay_zero B hy,sub_zero] at ht
    have hu := mul_le_mul_of_nonneg_right (hw x (mem_univ x))
      (show 0 ≤ 1/Q.P w y by positivity)
    rw [mul_one_div,div_self hp.ne'] at hu
    rw [delay]
    split
    · positivity
    linarith

theorem limit (x : X) : Tendsto (fun n => Q.delay B n x) atTop (𝓝 (Q.duration B x)) := by
  obtain ⟨C,hC⟩ := h.bounded
  exact tendsto_atTop_ciSup (fun i j hij => Q.delay_mono B hij x)
    ⟨C,by rintro _ ⟨n,rfl⟩; exact hC n x⟩

theorem nonneg (x) : 0 ≤ Q.duration B x :=
  ge_of_tendsto' (h.limit x) (fun n => Q.delay_nonneg B n x)

theorem eq (x) : Q.duration B x = if B x then 0 else 1 + Q.T (Q.duration B) x := by
  have ht := (h.limit x).comp (tendsto_add_atTop_nat 1)
  simp only [Function.comp_def,delay] at ht
  apply tendsto_nhds_unique ht
  split
  next => exact tendsto_const_nhds
  next =>
    simp only [apply]
    exact tendsto_const_nhds.add (tendsto_finsetSum _ fun i _ =>
      tendsto_const_nhds.mul (h.limit i))

theorem zero {y} (hy : B y) : Q.duration B y = 0 :=
  (h.eq y).trans (ite_eq_left hy)

theorem compare {g : X → ℝ} (hb : ∀ y, B y → g y ≤ 0)
    (hd : ∀ x, ¬B x → g x ≤ Q.T g x) (x : X) : g x ≤ 0 := by
  obtain ⟨w,_,hw⟩ := exists_max_image univ g ⟨x,mem_univ x⟩
  by_cases hm : B w
  · exact (hw x (mem_univ x)).trans (hb w hm)
  obtain ⟨y,hy⟩ := h.1
  have he := Q.T_drop (f := g) (c := g w) (y := y) (fun i => hw i (mem_univ i)) w
  exact (hw x (mem_univ x)).trans ((sub_nonpos.mp
    (nonpos_of_mul_nonpos_right (by linarith [hd w hm] : Q.P w y * (g w - g y) ≤ 0)
      (h.2 w y))).trans (hb y hy))

theorem subsolution {g : X → ℝ} {c : ℝ} (hb : ∀ y, B y → g y ≤ 0)
    (hd : ∀ x, ¬B x → g x ≤ c + Q.T g x) (x : X) :
    g x ≤ c * Q.duration B x := by
  suffices (g - c • Q.duration B) x ≤ 0 from sub_nonpos.mp this
  apply h.compare
  · intro y hy
    simpa [h.zero hy] using hb y hy
  intro i hi
  rw [map_sub,map_smul,Pi.sub_apply,Pi.sub_apply,Pi.smul_apply,Pi.smul_apply,
    smul_eq_mul,smul_eq_mul,h.eq i,ite_eq_right hi]
  linarith [hd i hi]

end absorbing
end Competing.FinChain
