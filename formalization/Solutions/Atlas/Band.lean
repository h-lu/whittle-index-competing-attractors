module
public import Solutions.Atlas.Interpolate
public import Solutions.Atlas.Records

/-! A rational certificate for an entire closed interval. The circular
grid test is only run at the left endpoint. Its unused error allowance
pays for a small simultaneous displacement of quota and sites. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Relation
namespace Competing.Atlas
variable {d k n : ℕ} {D : Arm d} {q u r w : ℝ} {L : AffineList d k}
  {R : Grid d (n+1) → Grid d (n+1) → Prop}

theorem shift {x y : Fin k → V d} (hd : D.Stochastic)
    (hm : D.mesh q (r/2) x n R) (hu : flowL d * |u-q| < gridRadius d n)
    (hv : ∀ i, tv (x i) (y i) < r/2) : D.capture u r y := by
  let ε := gridRadius d n - flowL d * |u-q|
  obtain ⟨f,hf⟩ := gridRound d n
  have hl (a b : V d) (he : D.jump u ε a b) : R (f a) (f b) := by
    obtain ⟨ha,ha'⟩ := hf a he.1
    obtain ⟨hb,hb'⟩ := hf b he.2.1
    refine hm.1 _ _ ⟨ha,hb,?_⟩
    have h := Arm.flow_bound hd u q a (Grid.pt (f a))
    rw [tv_symm a] at h
    have ht := he.2.2
    unfold ε at ht
    linarith [tv_triangle (Grid.pt (f b)) b (D.fluid q (Grid.pt (f a))),
      tv_triangle b (D.fluid u a) (D.fluid q (Grid.pt (f a))),
      mul_le_mul_of_nonneg_left ha' (flowL_pos d).le]
  have hw (a b : V d) (ht : TransGen (D.jump u ε) a b) : R (f a) (f b) := by
    induction ht with
    | single h₁ => exact hl _ _ h₁
    | tail _ h₁ ih => exact hm.2.1 _ _ _ ih (hl _ _ h₁)
  refine ⟨ε,sub_pos.mpr hu,fun a ha => ?_⟩
  obtain ⟨i,hi⟩ := hm.2.2 _ (hw a a ha)
  refine ⟨i,?_⟩
  have ht := (hf a ha.valid).2
  rw [tv_symm] at ht
  linarith [tv_triangle a (Grid.pt (f a)) (x i),tv_triangle a (x i) (y i),hv i]

def cell (D : Arm d) (q u r : ℝ) (L : AffineList d k) (n : ℕ)
    (R : Grid d (n+1) → Grid d (n+1) → Prop) :=
  0 < r ∧ flowL d * (u-q) < gridRadius d n ∧
  (∀ i, Safe r q (L.site q i) q (L.site q i) ∧ Safe r q (L.site q i) u (L.site u i) ∧
    D.fluid q (L.site q i) = L.site q (L.perm i) ∧
    D.fluid u (L.site u i) = L.site u (L.perm i) ∧
    tv (L.site q i) (L.site u i) < r/2) ∧
  (∀ i j, i ≠ j → (flowL d + 6 : ℝ)*r < tv (L.site q i) (L.site q j)) ∧
  D.mesh q (r/2) (L.site q) n R

theorem cell.cover (h : cell D q u r L n R) (hd : D.Stochastic)
    (hqu : q < u) (hw : w ∈ Set.Icc q u) :
    (∀ i, Safe r q (L.site q i) w (L.site w i)) ∧
    (∀ i, D.fluid w (L.site w i) = L.site w (L.perm i)) ∧
    D.frame w r (L.site w) ∧ D.capture w r (L.site w) := by
  obtain ⟨hr,hg,hp,he,hm⟩ := h
  obtain ⟨s,t,hs,ht,hst,hw'⟩ := between hqu hw
  have ha (i) : Safe r q (L.site q i) w (L.site w i) := by
    rw [hw',site_blend L i q u hst]
    exact (hp i).1.blend (hp i).2.1 hs ht hst
  have hb (i) : D.fluid w (L.site w i) = L.site w (L.perm i) := by
    rw [hw',site_blend L i q u hst,site_blend L (L.perm i) q u hst,
      (hp i).1.fluid_blend D (hp i).2.1 hr hs ht hst,(hp i).2.2.1,(hp i).2.2.2.1]
  have hc (i) : tv (L.site q i) (L.site w i) < r/2 := by
    rw [tv_symm,hw',site_blend L i q u hst,show s = 1-t by linarith,
      sub_smul,one_smul,
      show ∀ a b : V d, a - t • a + t • b = a + t • (b-a) by
        intro a b; rw [smul_sub]; abel,
      tv_smul,abs_of_nonneg ht,tv_symm]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (tv_nonneg ..) (by linarith)) (hp i).2.2.2.2
  refine ⟨ha,hb,⟨hr,fun i => ⟨(ha i).1,(ha i).margins,⟨_,hb i⟩,
    ⟨L.perm.symm i,by rw [hb,Equiv.apply_symm_apply]⟩⟩,?_⟩,shift hd hm ?_ hc⟩
  · intro i j hij
    have hj := hc j
    rw [tv_symm] at hj
    linarith [he i j hij,hc i,tv_triangle (L.site q i) (L.site w i) (L.site q j),
      tv_triangle (L.site w i) (L.site w j) (L.site q j)]
  · rw [abs_of_nonneg (sub_nonneg.mpr hw.1)]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (sub_le_sub_right hw.2 q) (flowL_pos d).le) hg

theorem cell.sound {C : Construction d}
    (h : cell C.D C.I.left C.I.right r L n R) (hd : C.D.Stochastic) (hi : C.I.nontrivial) :
    L.complete C.D C.I ∧ Candidate.fixedLocalMaps C L := by
  have hh (s) (hs : s ∈ C.I.closed) := h.cover hd (by exact_mod_cast hi.2.1) hs
  have he : L.complete C.D C.I := by
    intro s hs
    obtain ⟨_,hf,hfr,hc⟩ := hh s hs
    have hu := hi.inside01 hs
    refine ⟨hfr.inj,fun x => ?_,hf⟩
    rw [hfr.exact hd ⟨hu.1.le,hu.2.le⟩ hc]
    exact exists_congr fun _ => eq_comm
  exact ⟨he,maps he h.1 fun s hs => (hh s hs).1⟩

end Competing.Atlas
