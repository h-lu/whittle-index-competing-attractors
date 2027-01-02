module
public import Solutions.Capacity.Last

/-! A shortage always uses active mass below the cutoff. Any positive
slack costs at least the smallest positive action slack divided by N. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology Real Finset
open scoped Classical
namespace Competing
open Support Candidate FinChain
variable {d : ℕ} {b : Budget} {C : Construction d} {a : CountRule d b}
  {Q : FinChain (State d)} {l : ℝ}

namespace Construction

def charge (C : Construction d) (a : CountRule d b) (x : Cell d b) := C.D.countCost b x.val (a x)
def free (C : Construction d) (a : CountRule d b) (x : Cell d b) := C.charge a x = 0
def basic (C : Construction d) (Q : FinChain (State d)) :=
  ∀ i u, C.D.slack 0 i u = 0 → ∀ j, C.D.P u i j = Q.P i j
def separated (C : Construction d) (l : ℝ) :=
  0 < l ∧ ∀ i u, C.D.slack 0 i u = 0 ∨ l ≤ C.D.slack 0 i u

theorem separation (hg : C.arm.good) : ∃ l, C.separated l := by
  obtain ⟨l,_,hl,_,hv⟩ := Arm.slack_range hg.1 hg.standard.2.1 0
  exact ⟨_,hl,fun i u => (hv i u).imp_right And.left⟩

theorem short_eq (C : Construction d) (i : Cell d b) :
    C.short i = max (b.alpha - through (Cell.pt i) C.D₀) 0 := by
  simp only [short,seats,Cell.pt,through,Budget.alpha,proportions,vec_apply,
    cast_sub_posPart,Nat.cast_sum,← sum_div,← sub_div]
  rw [← max_div_div_right b.N_real.le,zero_div]

theorem short_unit (C : Construction d) (b : Budget) :
    (0:Cell d b → ℝ) ≤ C.short ∧ C.short ≤ fun _ : Cell d b => 1 := by
  refine ⟨fun i => div_nonneg (Nat.cast_nonneg _) b.N_real.le,fun i => ?_⟩
  exact (div_le_one b.N_real).mpr (Nat.cast_le.mpr ((Nat.sub_le ..).trans b.lt.le))

theorem charge_scale (C : Construction d) (a : CountRule d b) (x : Cell d b) :
    b.N*C.charge a x =
      ∑ i, ∑ u, (groupSize x.val (a x) i u:ℝ)*C.D.slack 0 i u :=
  mul_div_cancel₀ _ b.N_real.ne'

theorem charge_short (hp : prices C) (hg : C.arm.good) (ha : Legal a) :
    C.cheapest • C.short ≤ C.charge a := by
  intro x
  have hh (i u) := Nat.cast_nonneg (α := ℝ) (groupSize x.val (a x) i u)
  let S := (Iic C.D₀)ᶜ
  have hv : b.K - C.seats x.val ≤ ∑ i ∈ S, a x i := by
    have ht := sum_add_sum_compl (Iic C.D₀) (a x)
    rw [(ha x).2.2] at ht
    have hs : ∑ i ∈ Iic C.D₀, a x i ≤ C.seats x.val := sum_le_sum fun i _ => (ha x).2.1 i
    unfold S
    omega
  have ht (i u) := mul_nonneg (hh i u) (Arm.slack_nonneg hg.1 hg.standard.2.1 0 i u)
  rw [Pi.smul_apply,smul_eq_mul,short,charge,Arm.countCost,← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ b.N_real.le
  have hu := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr hv)
    hp.2.2.2.2.2.1.le
  rw [Nat.cast_sum,mul_sum] at hu
  refine hu.trans (le_trans (b := ∑ i ∈ S, ∑ u, (groupSize x.val (a x) i u:ℝ)*C.D.slack 0 i u)
    (sum_le_sum fun i hi => ?_) (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun i _ _ => sum_nonneg fun u _ => ht i u)))
  have he := hp.2.2.2.2.2.2.1 i (lt_of_not_ge (mt mem_Iic.mpr (mem_compl.mp hi)))
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)).trans
    (single_le_sum (fun u _ => ht i u) (mem_univ true))

theorem all_free (hg : C.arm.good) {x : Cell d b} :
    C.free a x ↔ ∀ i u, 0 < groupSize x.val (a x) i u → C.D.slack 0 i u = 0 := by
  have hn (i u) := mul_nonneg (Nat.cast_nonneg (α := ℝ) (groupSize x.val (a x) i u))
    (Arm.slack_nonneg hg.1 hg.standard.2.1 0 i u)
  unfold free
  rw [← mul_eq_zero_iff_left b.N_real.ne',C.charge_scale]
  constructor
  · intro h i u hu
    have he := (sum_eq_zero_iff_of_nonneg (fun j _ => sum_nonneg fun v _ => hn j v)).mp h
    have hv := (sum_eq_zero_iff_of_nonneg (fun v _ => hn i v)).mp (he i (mem_univ _)) u (mem_univ _)
    exact (mul_eq_zero.mp hv).resolve_left (Nat.cast_pos.mpr hu).ne'
  intro h
  exact sum_eq_zero fun i _ => sum_eq_zero fun u _ => by
    rcases Nat.eq_zero_or_pos (groupSize x.val (a x) i u) with hv|hv
    · rw [hv,Nat.cast_zero,zero_mul]
    rw [h i u hv,mul_zero]

theorem basic.same (hb : C.basic Q) (hg : C.arm.good) (ha : Legal a) :
    (Q.collected hg.1.1 b).sameOn (Arm.kernel hg.1 a ha) (C.free a) := by
  intro i hi f
  rw [FinChain.apply,FinChain.apply]
  exact sum_congr rfl fun j _ => congrArg (· * f j)
    (Arm.cost_row hg.1 i (ha i) Q (fun s u h => hb s u ((all_free hg).mp hi s u h)) j).symm

theorem separated.rare (hl : C.separated l) (hg : C.arm.good) (ha : Legal a) :
    miss (C.free a) ≤ ((b.N:ℝ)/l) • C.charge a := by
  intro x
  rw [miss,Pi.smul_apply,smul_eq_mul]
  split
  · exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) hl.1.le) (cost hg (ha x)).1
  next hx =>
    rw [div_mul_eq_mul_div,le_div_iff₀ hl.1,one_mul,C.charge_scale]
    rw [all_free hg] at hx
    push Not at hx
    obtain ⟨i,u,hu,hs⟩ := hx
    have hn (j v) := mul_nonneg (Nat.cast_nonneg (α := ℝ) (groupSize x.val (a x) j v))
      (Arm.slack_nonneg hg.1 hg.standard.2.1 0 j v)
    have hv : (1:ℝ) ≤ groupSize x.val (a x) i u := by exact_mod_cast hu
    exact ((hl.2 i u).resolve_left hs).trans
      ((le_mul_of_one_le_left (Arm.slack_nonneg hg.1 hg.standard.2.1 ..) hv).trans
        ((single_le_sum (fun v _ => hn i v) (mem_univ u)).trans
          (single_le_sum (fun j _ => sum_nonneg fun v _ => hn j v) (mem_univ i))))

end Construction
end Competing
