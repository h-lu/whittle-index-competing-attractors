module
public import Solutions.Memory.Signs

/-! Realization of strictly ordered prices for the actual positive
word arm, with exact coefficients for the charge-zero slacks. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace Competing.Memory
open Node Mass Pricing
variable {m p : ℕ}

theorem size_pos (m p : ℕ) : 0 < size m p :=
  Fintype.card_pos_iff.mpr ⟨spare⟩

def readBit (k : Age p) (w : Word p) : ℚ := if w k then 1 else 0

def highTest (x : Node m p) : ℚ := if top x then 1 else 0
def readTest (x : Node m p) : ℚ := if above x then 1 else 0

namespace Hardware
variable (A : Hardware m p)

def slope (i : Ctrl m) (k : Age p) :=
  A.ρ^(k.val+1) * (A.birth i true (readBit k) - A.birth i false (readBit k))

def mult (x : Node m p) := 1 + A.response x highTest
def slopes : Prop := ∀ i, 0 < 1 + ∑ k, A.slope i k

theorem mult_ctrl (i) : A.mult (ctrl i) = 1 + ∑ k, A.slope i k := by
  rw [mult,response_apply];rfl

theorem mult_pos (hs : A.slopes) (x) : 0 < A.mult x := by
  cases x with
  | ctrl i => rw [mult_ctrl];exact hs i
  | _ => simp [mult,response]

def design (v : QVec (size m p)) : Design (size m p) where
  P a i j := coeff (A.step a (num.symm i)) (num.symm j)
  θ i j := coeff (A.response (num.symm i)) (num.symm j)
  ν := v

abbrev arm (v : QVec (size m p)) := (A.design v).arm

theorem transition (v) (a) (x y : Node m p) :
    (A.arm v).transition a (num x) (num y) = coeff (A.step a x) y := by
  simp [arm,Design.arm,design]

theorem top_cut (v) (i) :
    ∑ j ∈ topBlock m p, (A.design v).θ i j = A.response (num.symm i) highTest := by
  simp only [design,partial_sum,top_mem];rfl

namespace Legal
variable {A} {v : QVec (size m p)} (h : A.Legal)
include h

theorem shift (v) (i j) :
    (A.design v).P true i j - (A.design v).P false i j = (A.design v).θ i j -
      ∑ k, (A.design v).θ i k * (A.design v).P false k j := by
  simp only [design]
  rw [change _ num (fun k => coeff (A.step false (num.symm k)) (num.symm j))]
  simp only [Function.comp_def,Equiv.symm_apply_apply]
  exact h.telescope (fun _ => false) (flag (num.symm j)) _

theorem memory (v) (i j) (ht : (A.design v).θ i j ≠ 0) : (A.design v).inert j := by
  obtain ⟨_,_,a,w,k,he,_⟩ := h.support ht
  simp only [Design.inert,design,he,step,go,response]
  exact ⟨fun _ => trivial,fun _ => rfl⟩

theorem valid (hs : A.slopes) (hv : StrictAnti v) : (A.design v).Valid := by
  refine ⟨size_pos ..,fun _ _ _ => h.step_pos ..,?_,?_,h.shift v,h.memory v,
    fun i => h.cuts _ (A.mult_pos hs (num.symm i)),hv⟩
  · intro a i
    change ∑ j, coeff _ (num.symm j) = 1
    rw [reindex,h.step_total]
  intro i
  change ∑ j, coeff _ (num.symm j) = 0
  rw [reindex,h.zero]

theorem realize (hs : A.slopes) (hv : StrictAnti v) :
    (A.arm v).good ∧ (A.arm v).real.bounded ∧ ∀ i, (A.arm v).real.index i = v i :=
  ⟨(h.valid hs hv).good,Arm.isBounded _,(h.valid hs hv).index⟩

theorem sides (hv : StrictAnti v) (hz : v (D₀ m p) = 0) : (A.design v).sides := by
  intro i j ht
  obtain ⟨x,rfl⟩ := num.surjective i
  obtain ⟨y,rfl⟩ := num.surjective j
  simp only [design,Equiv.symm_apply_apply] at ht
  obtain ⟨l,rfl,a,w,k,rfl,_⟩ := h.support ht
  rcases slot_side a w k l with ⟨hu,hh⟩|⟨hu,hh⟩
  · left
    have he : num (slot a w k : Node m p) < D₀ m p :=
      (slot_side a w k (d0 m)).resolve_right (fun h' => by simp [hu] at h') |>.2
    exact ⟨Rat.cast_pos.mpr (hz.symm.trans_lt (hv he)),Rat.cast_lt.mpr (hv hh)⟩
  right
  have he : D₀ m p < num (slot a w k : Node m p) :=
    (slot_side a w k (d0 m)).resolve_left (fun h' => by simp [hu] at h') |>.2
  exact ⟨Rat.cast_nonpos.mpr ((hv he).trans_eq hz).le,Rat.cast_le.mpr (hv hh).le⟩

theorem factor (hv : StrictAnti v) (hz : v (D₀ m p) = 0) (i) :
    (A.design v).factor i = A.mult (num.symm i) := by
  have hv' (j) (ht : (A.design v).θ i j ≠ 0) :
      j ∈ high (A.design v).v 0 ↔ j ∈ topBlock m p := by
    obtain ⟨l,_,a,w,k,he,_⟩ := h.support ht
    simp only [high,topBlock,mem_filter,mem_univ,true_and,he,Design.v,design,Rat.cast_pos]
    rw [top]
    have hh : num (slot a w k : Node m p) = j := (congrArg num he.symm).trans (num.apply_symm_apply _)
    rw [← hh]
    rcases slot_side a w k (d0 m) with ⟨hu,hl⟩|⟨hu,hr⟩
    · exact iff_of_true (hz.symm.trans_lt (hv hl)) hu
    exact iff_of_false ((hv hr).trans_eq hz).not_gt (by simp [hu])
  rw [Design.factor,mult,← top_cut A v i,Rat.cast_add,Rat.cast_one,Rat.cast_sum]
  congr 1
  rw [← sum_filter_of_ne (s := high _ _) (p := fun j => (A.design v).θ i j ≠ 0)
    (by intro j _ hn; exact fun h' => hn (by simp [Design.t,h'])),
    ← sum_filter_of_ne (s := topBlock _ _) (p := fun j => (A.design v).θ i j ≠ 0)
    (by intro j _ hn; exact fun h' => hn (by simp [h']))]
  refine sum_congr ?_ (fun _ _ => rfl)
  ext j
  rw [mem_filter,mem_filter]
  exact and_congr_left (hv' j)

end Legal
end Hardware
end Competing.Memory
