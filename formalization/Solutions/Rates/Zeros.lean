module
public import Solutions.Rates.Tree

/-! A zero-action return forces chain recurrence. On a finite recurrent
set all sufficiently accurate circular walks respect the orbit labels. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Relation Finset
open scoped Classical
namespace Competing.Arm
variable {d : ℕ} {D : Arm d} {q e c : ℝ} {x y z : V d} {n : ℕ} {E : Orbit d}

theorem Route.walk (h : D.Route q x y n c) (hD : D.Stochastic) (hP : D.positive)
    (he : 0 < e) (hc : c ≤ e^2) : TransGen (D.jump q e) x y := by
  have step {a b} (ha : simplex a) (hb : simplex b) (h : D.oneCost q a b ≤ e^2) :
      D.jump q e a b :=
    ⟨ha,hb,le_of_sq_le_sq (by linarith [oneCost_pinsker hD hP q ha hb,sq_nonneg e]) he.le⟩
  induction h with
  | one hx hy hb => exact .single (step hx hy (hb.trans hc))
  | cons hx ht hb ih =>
    exact .head (step hx ht.start (by linarith [ht.nonneg hD hP]))
      (ih (by linarith [oneCost_nonneg hD hP q hx ht.start]))

theorem passage_walk (hD : D.Stochastic) (hP : D.positive)
    (hx : simplex x) (hy : Competing.simplex y) (h : D.passage q x y = 0) (he : 0 < e) :
    TransGen (D.jump q e) x y := by
  obtain ⟨_,hw⟩ := Route.approx D q hx hy (pow_pos he 2)
  exact hw.walk hD hP he (by rw [h,zero_add])

theorem close_circles (hD : D.Stochastic) (q : ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ a, D.circle q ε a → ∃ u, D.chain q u ∧ tv a u < r := by
  refine enclosure hD q (S := {a | ∃ u, D.chain q u ∧ tv a u < r}) ?_
    (fun a ha => ⟨a,ha,by simpa⟩)
  refine isOpen_iff_forall_mem_open.mpr ?_
  rintro a ⟨u,hu,ha⟩
  exact ⟨{b | tv b u < r},fun b hb => ⟨u,hu,hb⟩,
    isOpen_lt (show Continuous (fun b => tv b u) by unfold tv; fun_prop) continuous_const,ha⟩

theorem orbit.same (hE : D.orbit q E) (h : D.finiteChain q) (hD : D.Stochastic)
    (hP : D.positive) (hx : x ∈ E) (hy : Competing.simplex y)
    (h1 : D.passage q x y = 0) (h2 : D.passage q y x = 0) : y ∈ E := by
  have hs := hE.simplex hD hx
  have go := fun {ε} (he : 0 < ε) => passage_walk hD hP hs hy h1 he
  have back := fun {ε} (he : 0 < ε) => passage_walk hD hP hy hs h2 he
  have cy : D.chain q y := chain_iff_circle.mpr fun _ he => (back he).trans (go he)
  obtain ⟨δ,hd,hδ⟩ := finite_sep h
  let r := δ/(flowL d + 2:ℝ)
  have hr : 0 < r := by unfold r; positivity
  have hr' : (flowL d + 2:ℝ)*r = δ := mul_div_cancel₀ _ (by positivity)
  obtain ⟨η,hη,hη'⟩ := close_circles hD q hr
  let e := min η r
  have he : 0 < e := lt_min hη hr
  have step {a b} (hab : D.jump q e a b) (hc : D.circle q e b)
      (ha : ∃ u ∈ E, tv a u < r) : ∃ u ∈ E, tv b u < r := by
    obtain ⟨u,hu,ht⟩ := ha
    obtain ⟨v,hv,hl⟩ := hη' b (hc.mono (min_le_left ..))
    have hm := hE.step_mem hu
    have heq : v = D.fluid q u := by
      by_contra hh
      have hi := hδ _ hv _ ((hE.periodic hD hm).chain hD) hh
      have hvb := tv_triangle v b (D.fluid q u)
      rw [tv_symm v b] at hvb
      linarith [hab.2.2.trans (min_le_right ..),tv_triangle b (D.fluid q a) (D.fluid q u),
        flow_lip hD q a u,mul_le_mul_of_nonneg_left ht.le (flowL_pos d).le]
    exact ⟨v,heq.symm ▸ hm,hl⟩
  have follow {z} (hw : TransGen (D.jump q e) x z) (hb : TransGen (D.jump q e) z x) :
      ∃ u ∈ E, tv z u < r := by
    induction hw with
    | single ha => exact step ha (hb.tail ha) ⟨x,hx,by simpa⟩
    | tail ht ha ih => exact step ha (hb.trans (ht.tail ha)) (ih (.head ha hb))
  obtain ⟨u,hu,ht⟩ := follow (go he) (back he)
  have heq : y = u := by
    by_contra hh
    have hi := hδ _ cy _ ((hE.periodic hD hu).chain hD) hh
    linarith [mul_nonneg (flowL_pos d).le hr.le]
  rwa [heq]

theorem rate_zero (h : D.finiteChain q) (hD : D.Stochastic) (hP : D.positive)
    (hy : Competing.simplex y) : D.rate q y = 0 ↔ ∃ E, D.minimizing q E ∧ y ∈ E := by
  constructor
  · intro hz
    obtain ⟨F,hF,hv⟩ := (h.min_zero hD hP hy).1
    obtain ⟨E,hE,he⟩ := rate_min h hD ⟨F,hF⟩ y
    obtain ⟨x,hx⟩ := hE.nonempty
    obtain ⟨z,ht⟩ := hF.nonempty
    have hs := hE.simplex hD hx
    have hs' := hF.simplex hD ht
    rw [hE.from_eq hD hP hx hy] at he
    rw [hF.to_eq hD hP hy ht] at hv
    have hm : D.minimizing q E := ⟨hE,by linarith [passage_nonneg hD hP q x y,u_nonneg h hD hE]⟩
    have h1 : D.passage q x y = 0 := by linarith [hm.2]
    have h2 : D.between q E F = 0 := by
      rw [hE.between_eq hF hD hP hx ht]
      exact le_antisymm (by linarith [passage_triangle hD hP q hs hy hs']) (passage_nonneg hD hP ..)
    have h3 := hm.reverse h hD hP hF h2
    rw [hF.between_eq hE hD hP ht hx] at h3
    exact ⟨E,hm,hE.same h hD hP hx hy h1 (le_antisymm
      (by linarith [passage_triangle hD hP q hy hs' hs]) (passage_nonneg hD hP ..))⟩
  · rintro ⟨_,hm,hy'⟩
    exact (hm.1.rate_eq h hD hP hy').trans hm.2

end Competing.Arm
