module
public import Solutions.Capacity.Zone

/-! Derive the replacement and policy bounds simultaneously. The
permanent comparison can be used before transfer is established. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology Real Finset
open scoped Classical
namespace Competing.Capacity
open Support Candidate FinChain
variable {d : ℕ} {C : Construction d} {D : Arm d} {b : Budget} {e δ c l : ℝ}
  {n : ℕ} {Q : FinChain (State d)} {r : ℝ → ℝ} {x : V d}

def Confined (C : Construction d) (r : ℝ → ℝ) (P : FinChain (Cell d b)) (e : ℝ) :=
  ∀ i, area C r i → P.T C.short i ≤ e ∧ P.T (miss (area C r)) i ≤ e

theorem Confined.mono {P : FinChain (Cell d b)} (h : Confined C r P c) (he : c ≤ e) :
    Confined C r P e :=
  fun i hi => ⟨(h i hi).1.trans he,(h i hi).2.trans he⟩

namespace Zone
variable (h : Zone C Q n r δ)
include h

theorem confine (hD : D.Stochastic)
    (hv : ∀ q ∈ C.J.closed, ∀ x ∈ ball C.π (r q), tv (D.fluid q x) C.π + δ ≤ C.a - q) :
    ∃ c, 0 < c ∧ ∀ᶠ b in budgets C.J.closed, Confined C r (Arm.wChain hD b) (b.decay c) := by
  obtain ⟨c,hc,hh⟩ := Arm.kernel_noise hD C.J.closed h.positive
  refine ⟨c,hc,?_⟩
  filter_upwards [hh,budgets.quota _] with b hb hq
  intro i hi
  have hu := hb whittle (legalW d b) i
  rw [Arm.rowMean_W hD] at hu
  exact h.step hq (hv _ hq _ hi) hu

theorem outer :
    ∀ᶠ b in budgets C.J.closed, ∃ f ∈ Set.Icc (0:ℝ) (b.decay (C.capRate b.alpha + δ/2)),
      ∀ i, ((Q.collected h.good.1.1 b).T^n) (miss (area C r)) i = f := by
  filter_upwards [outside h.good.1.1 h.regions.2.2.1 h.full _ (half_pos h.positive),
    budgets.quota _] with b hb hq
  refine ⟨_,⟨?_,(hb _ (h.radius hq).le).trans (b.decay_anti.antitone
    (by linarith [(h.margins _ hq).gap] : C.capRate b.alpha+δ/2 ≤ 2*(r b.alpha)^2-δ/2))⟩,
    Q.reset h.good.1.1 h.length h.reset _⟩
  exact sum_nonneg fun i _ => mul_nonneg (prod_nonneg fun _ _ => (h.full _).le)
    ((miss_unit _).1 (cellOf i))

theorem supply :
    ∃ e l : ℝ, 0 < e ∧ ∀ᶠ b in budgets C.J.closed, Ready C b n e l ∧
      Window (b := b) C Q (area C r) n (b.decay (4*e)) l (tailProb C b e) ∧
      Confined C r (Arm.wChain h.good.1 b) (b.decay (4*e)) := by
  obtain ⟨l,hl⟩ := Construction.separation h.good
  obtain ⟨a,ha,hh⟩ := h.confine (Q.stochastic h.good.1.1) (fun _ hq _ hx => (h.center hq hx).1)
  obtain ⟨u,hu,hv⟩ := h.confine h.good.1 (fun _ hq _ hx => (h.center hq hx).2)
  let v := min (δ/2) (min a u)
  have hv' : 0 < v := lt_min (half_pos h.positive) (lt_min ha hu)
  let e := v/4
  have he : 0 < e := by unfold e;positivity
  have he' : 4*e = v := by unfold e;ring
  have ha' : 4*e ≤ a := he'.trans_le ((min_le_right ..).trans (min_le_left ..))
  have hu' : 4*e ≤ u := he'.trans_le ((min_le_right ..).trans (min_le_right ..))
  have hd : 4*e ≤ δ/2 := he'.trans_le (min_le_left ..)
  refine ⟨e,l,he,?_⟩
  filter_upwards [ready h.price h.nontrivial he hl.1 n,hh,hv,h.outer] with b hb ha₁ hu₁ ho
  have hf := ha₁.mono (b.decay_anti.antitone ha')
  refine ⟨hb,⟨h.good,h.price,h.rows,hl,(b.decay_pos _).le,?_,?_,fun i hi => (hf i hi).1,
    fun i hi => (hf i hi).2⟩,hu₁.mono (b.decay_anti.antitone hu')⟩
  · obtain ⟨f,⟨hp,ht⟩,hreset⟩ := ho
    refine ⟨f,⟨hp,ht.trans ?_⟩,hreset⟩
    rw [tailProb,← b.decay_add]
    exact b.decay_anti.antitone (add_le_add le_rfl hd)
  intro i
  exact (Q.reset h.good.1.1 h.length h.reset C.short i).trans
    (Construction.iid_shortage h.regions.2.2.1 b)

theorem fix (hq : b.alpha ∈ C.J.closed) {a : CountRule d b} (ha : Legal a)
    (hw : ∀ i, area C r i → a i = whittle i)
    (hc : Confined C r (Arm.wChain h.good.1 b) c)
    (ht : (Arm.kernel h.good.1 a ha).absorbing C.base ∧
      ∀ i, (Arm.kernel h.good.1 a ha).duration C.base i ≤ e) :
    Repair C (area C r) c e a h.good.1 ha := by
  obtain ⟨h1,h2⟩ := ht.1.larger (h.contains hq) ht.2
  have hv (i) (hi : area C r i) := Arm.kernel_mono h.good.1 ha (legalW d b) i (hw i hi)
  refine ⟨?_,fun i hi => (hv i hi _).trans_le (hc i hi).1,
    fun i hi => (hv i hi _).trans_le (hc i hi).2,h1,h2⟩
  intro i hi
  rw [Construction.charge,hw i hi]
  exact (h.agrees hq i hi).2.2

theorem compare (hs : C.swapLands) : ∃ c, permanentComparison C C.J.closed C.Vstar c := by
  obtain ⟨e,l,he,hh⟩ := h.supply
  refine permanent h.price h.nontrivial he ?_
  filter_upwards [hh,hs.durations h.good h.regions he,budgets.quota _] with b hb ht hq
  exact hb.1.bounds hb.2.1 (h.fix hq (C.rLegal b) (fun i hi => (h.agrees hq i hi).1) hb.2.2 ht)

theorem sharp (hs : C.swapLands) (ht : transfer C) (hp : pulse C) (ha : C.allEntrances)
    (hi : C.I.closed ⊆ C.J.closed) :
    hardCost C ∧ ∃ c : ℝ, 0 < c ∧ ∀ᶠ b in budgets C.J.closed, ∀ ι,
      C.dB b ι ≤ b.decay (C.capRate b.alpha + c) := by
  obtain ⟨e,l,he,hh⟩ := h.supply
  have hb : ∀ᶠ b in budgets C.J.closed, (Bounds C b e ∧ ∀ ι,
      C.Vstar - C.VB b ι ≤ (1+4*b.decay e)*mainTerm C b) ∧
      ∀ ι, C.dB b ι ≤ b.decay (C.capRate b.alpha + e/2) := by
    filter_upwards [hh,hs.durations h.good h.regions he,hp.durations ht h.regions ha he,
      budgets.quota _,h.price.main_leak h.nontrivial he] with b hw hr hu hq hm
    have hr' := h.fix hq (C.rLegal b) (fun i hi => (h.agrees hq i hi).1) hw.2.2 hr
    have hu' := h.fix hq (C.bLegal b) (fun i hi => (h.agrees hq i hi).2.1) hw.2.2 hu
    exact ⟨⟨hw.1.bounds hw.2.1 hr',hw.1.triggered hw.2.1 hu'⟩,
      fun ι => (hw.1.frequency hw.2.1 hu' hp hq (h.off hq) ι).trans hm⟩
  exact ⟨hard h.good.1 h.price h.nontrivial hi he ((hb.filter_mono (budgets.mono hi)).mono
    fun _ h => h.1),_,half_pos he,hb.mono fun _ h => h.2⟩

end Zone
end Competing.Capacity
