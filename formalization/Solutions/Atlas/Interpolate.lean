module
public import Solutions.Atlas.Response
public import Solutions.Lemma2_3

/-! Interpolation on a common quota cell. Endpoint checks at each site
suffice for the simplex, strict margins, the weak cuts and the arrows. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
namespace Competing.Atlas
variable {d k : ℕ} {q u r a b s t : ℝ} {x y : V d}

theorem blend_gt (ha : r < a) (hb : r < b) (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s+t = 1) :
    r < s*a+t*b := by
  have h := add_le_add (mul_le_mul_of_nonneg_left (min_le_left a b) hs)
    (mul_le_mul_of_nonneg_left (min_le_right a b) ht)
  rw [← add_mul,hst,one_mul] at h
  exact (lt_min ha hb).trans_le h

theorem Side.blend (h : Side r a a) (g : Side r a b) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hst : s+t = 1) : Side r a (s*a+t*b) := by
  rcases g with ⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩
  · exact Or.inl ⟨ha,by rw [ha,hb]; ring⟩
  · have h' : 4*r < a := by unfold Side at h; rcases h with h|h|h <;> linarith
    exact Or.inr (Or.inl ⟨ha,blend_gt h' hb hs ht hst⟩)
  have h' : a < -(4*r) := by unfold Side at h; rcases h with h|h|h <;> linarith
  exact Or.inr (Or.inr ⟨ha,by linarith [blend_gt (neg_lt_neg h') (neg_lt_neg hb) hs ht hst]⟩)

theorem Side.plus (h : Side r a a) (g : Side r a b) (hr : 0 < r)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s+t = 1) :
    max (s*a+t*b) 0 = s * max a 0 + t * max b 0 := by
  have H := h.blend g hs ht hst
  rcases g with ⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩
  · simp [ha,hb]
  · have hc : 4*r < s*a+t*b := by rcases H with H|H|H <;> linarith
    rw [max_eq_left (by linarith),max_eq_left ha.le,max_eq_left (by linarith)]
  have hc : s*a+t*b < -(4*r) := by rcases H with H|H|H <;> linarith
  rw [max_eq_right (by linarith),max_eq_right ha.le,max_eq_right (by linarith)]
  ring

theorem blend_cut (s t q u : ℝ) (x y : V d) (A : Finset (State d)) :
    s*q+t*u - ∑ j ∈ A, (s • x + t • y) j =
      s*(q-∑ j ∈ A, x j)+t*(u-∑ j ∈ A, y j) := by
  simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,sum_add_distrib,← mul_sum]
  ring

theorem Safe.blend (h : Safe r q x q x) (g : Safe r q x u y)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s+t = 1) :
    Safe r q x (s*q+t*u) (s • x + t • y) := by
  refine ⟨h.1.combo g.1 hs ht hst,fun i =>
    ⟨blend_gt (h.2 i).1 (g.2 i).1 hs ht hst,?_,?_⟩⟩
  · unfold before
    rw [blend_cut]
    exact (h.2 i).2.1.blend (g.2 i).2.1 hs ht hst
  · unfold through
    rw [blend_cut]
    exact (h.2 i).2.2.blend (g.2 i).2.2 hs ht hst

theorem Safe.alloc_blend (h : Safe r q x q x) (g : Safe r q x u y) (hr : 0 < r)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s+t = 1) (i : State d) :
    Arm.allocation (s*q+t*u) (s • x + t • y) i =
      s * Arm.allocation q x i + t * Arm.allocation u y i := by
  have hb : s*q+t*u-before (s • x+t • y) i = s*(q-before x i)+t*(u-before y i) :=
    blend_cut ..
  have hu : s*q+t*u-through (s • x+t • y) i = s*(q-through x i)+t*(u-through y i) :=
    blend_cut ..
  rw [alloc (h.blend g hs ht hst).1,alloc h.1,alloc g.1,hb,hu,
    (h.2 i).2.1.plus (g.2 i).2.1 hr hs ht hst,(h.2 i).2.2.plus (g.2 i).2.2 hr hs ht hst]
  ring

theorem Safe.fluid_blend (D : Arm d) (h : Safe r q x q x) (g : Safe r q x u y) (hr : 0 < r)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s+t = 1) :
    D.fluid (s*q+t*u) (s • x + t • y) = s • D.fluid q x + t • D.fluid u y := by
  have hz (i a) : z (s*q+t*u) (s • x + t • y) i a =
      s * z q x i a + t * z u y i a := by
    cases a <;> simp [z,h.alloc_blend g hr hs ht hst]; ring
  ext i
  simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,Arm.fluid_apply,hz,add_mul,
    mul_assoc,sum_add_distrib,← mul_sum]

theorem site_blend (L : AffineList d k) (j) (q u : ℝ) (hst : s+t = 1) :
    L.site (s*q+t*u) j = s • L.site q j + t • L.site u j := by
  simp only [AffineList.site,smul_add,smul_smul]
  rw [add_add_add_comm,← add_smul,hst,one_smul,← add_smul]

theorem between {w : ℝ} (h : q < u) (hw : w ∈ Set.Icc q u) :
    ∃ s t, 0 ≤ s ∧ 0 ≤ t ∧ s+t = 1 ∧ w = s*q + t*u := by
  refine ⟨(u-w)/(u-q),(w-q)/(u-q),div_nonneg (sub_nonneg.mpr hw.2) (sub_nonneg.mpr h.le),
    div_nonneg (sub_nonneg.mpr hw.1) (sub_nonneg.mpr h.le),?_,?_⟩ <;>
    field_simp [(sub_pos.mpr h).ne'] <;> ring

end Competing.Atlas
