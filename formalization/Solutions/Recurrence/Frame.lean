module
public import Solutions.Recurrence.Local

/-! A finite enclosure and doubling certificate. The same enclosure
applies to every vertex of a sufficiently accurate circular list.
This makes a separate test of bounded two-sided segments unnecessary. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Relation Filter Function Topology
open scoped Classical
namespace Competing.Arm
variable {d k : ℕ} {D : Arm d} {q r : ℝ} {x : V d} {a : Fin k → V d}

def frame (D : Arm d) (q r : ℝ) (a : Fin k → V d) : Prop :=
  0 < r ∧
  (∀ i, simplex (a i) ∧ Margins q r (a i) ∧
    (∃ j, D.fluid q (a i) = a j) ∧ (∃ j, D.fluid q (a j) = a i)) ∧
  ∀ i j, i ≠ j → (flowL d + 4 : ℝ) * r < tv (a i) (a j)

def capture (D : Arm d) (q r : ℝ) (a : Fin k → V d) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ x, D.circle q ε x → ∃ i, tv x (a i) < r

theorem frame.inj (h : D.frame q r a) : Injective a := by
  intro i j e
  by_contra hn
  have ht := h.2.2 i j hn
  rw [e,tv_self] at ht
  exact (mul_pos (by positivity) h.1).not_ge ht.le

theorem frame.cycle (h : D.frame q r a) (i : Fin k) : ∃ n, D.period q (a i) n := by
  choose f hf using fun i => (h.2.1 i).2.2.1
  have hs : Surjective f := by
    intro j
    obtain ⟨b,hb⟩ := (h.2.1 j).2.2.2
    exact ⟨b,h.inj ((hf _).symm.trans hb)⟩
  have hm : Semiconj a f (D.fluid q) := fun j => (hf j).symm
  obtain ⟨n,hn,he⟩ := (Finite.injective_iff_surjective.mpr hs).mem_periodicPts i
  exact period_of_return (h.2.1 i).1 hn ((hm.iterate_right n i).symm.trans (congrArg a he))

theorem frame.unique (h : D.frame q r a) {i j : Fin k} (hi : tv x (a i) < 2*r)
    (hj : tv x (a j) < r) : i = j := by
  by_contra he
  have hs := h.2.2 i j he
  have hb := tv_triangle (a i) x (a j)
  rw [tv_symm (a i) x] at hb
  linarith [mul_pos (flowL_pos d) h.1,h.1]

theorem frame.next (h : D.frame q r a) (hD : D.Stochastic) {i j : Fin k}
    {y : V d} (hi : tv x (a i) < r) (hj : tv y (a j) < r)
    (he : tv y (D.fluid q x) ≤ r) : D.fluid q (a i) = a j := by
  obtain ⟨l,hl⟩ := (h.2.1 i).2.2.1
  rw [hl]
  by_contra hn
  have hs := h.2.2 l j (fun e => hn (congrArg a e))
  have ht := flow_lip hD q x (a i)
  rw [hl,tv_symm] at ht
  linarith [tv_triangle (a l) (D.fluid q x) (a j), tv_triangle (D.fluid q x) y (a j),
    tv_symm y (D.fluid q x),mul_lt_mul_of_pos_left hi (flowL_pos d),h.1]

theorem frame.double (h : D.frame q r a) (hD : D.Stochastic) (hq : q ∈ Set.Icc (0:ℝ) 1)
    (hc : D.capture q r a) {i : Fin k} (hx : D.chain q x) (hi : tv x (a i) < r) :
    D.chain q (expand (a i) x) := by
  obtain ⟨ε,hε,hc⟩ := hc
  refine chain_iff_circle.mpr fun δ hδ => ?_
  let e := min ε (min r (δ/2))
  have hp : 0 < e := lt_min hε (lt_min h.1 (half_pos hδ))
  have he : e ≤ ε := min_le_left ..
  have hr : e ≤ r := (min_le_right ..).trans (min_le_left ..)
  have hd : e ≤ δ/2 := (min_le_right ..).trans (min_le_right ..)
  have hg : ∀ y, D.circle q e y → ∃ j, tv y (a j) < r := fun y hy => hc y (hy.mono he)
  have hx' := chain_iff_circle.mp hx e hp
  let f := fun y => if hy : D.circle q e y then expand (a (hg y hy).choose) y else y
  have hf (y) (hy : D.circle q e y) :
      ∃ j, tv y (a j) < r ∧ f y = expand (a j) y := by
    exact ⟨_,(hg y hy).choose_spec,by simp [f,hy]⟩
  obtain ⟨j,hj,hf'⟩ := hf x hx'
  rw [h.unique (by linarith [h.1] : tv x (a i) < 2*r) hj,← hf']
  apply map_circular f _ hx'
  intro y z hyz hy hz
  obtain ⟨b,hb,eb⟩ := hf y hy
  obtain ⟨c,hl,el⟩ := hf z hz
  have hbc := h.next hD hb hl (hyz.2.2.trans hr)
  have mb := (h.2.1 b).2.1
  have mc := (h.2.1 c).2.1
  rw [eb,el]
  refine ⟨mb.valid (h.2.1 b).1 hyz.1 hb,mc.valid (h.2.1 c).1 hyz.2.1 hl,?_⟩
  rw [mb.fluid (h.2.1 b).1 hyz.1 hb hq,hbc,tv_expand]
  linarith [hyz.2.2]

theorem frame.exact (h : D.frame q r a) (hD : D.Stochastic) (hq : q ∈ Set.Icc (0:ℝ) 1)
    (hc : D.capture q r a) (x : V d) : D.chain q x ↔ ∃ i, x = a i := by
  have hclose {y : V d} (hy : D.chain q y) : ∃ i, tv y (a i) < r := by
    obtain ⟨e,he,hg⟩ := hc
    exact hg _ (chain_iff_circle.mp hy _ he)
  constructor
  · intro hx
    obtain ⟨i,hi⟩ := hclose hx
    refine ⟨i,?_⟩
    by_contra hn
    have hb (n : ℕ) : ∃ y, D.chain q y ∧ tv y (a i) < r ∧ tv y (a i) = 2^n * tv x (a i) := by
      induction n with
      | zero => exact ⟨_,hx,hi,by simp⟩
      | succ n ih =>
        obtain ⟨y,hy,hy',he⟩ := ih
        have Hz := h.double hD hq hc hy hy'
        obtain ⟨j,hj⟩ := hclose Hz
        have hij := h.unique (i := i) (by rw [tv_expand_center]; linarith) hj
        subst j
        exact ⟨_,Hz,hj,by rw [tv_expand_center,he,pow_succ]; ring⟩
    obtain ⟨n,hn'⟩ := pow_unbounded_of_one_lt (r/tv x (a i)) (by norm_num : (1:ℝ)<2)
    obtain ⟨y,_,hy,he⟩ := hb n
    exact hy.not_ge (((div_lt_iff₀ (tv_pos hn)).mp hn').le.trans_eq he.symm)
  · rintro ⟨i,rfl⟩
    obtain ⟨_,hp⟩ := h.cycle i
    exact hp.chain hD

end Competing.Arm
