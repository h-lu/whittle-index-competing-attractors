module
public import Solutions.Component.Quiet

/-! The upper drift once firing is excluded. Apply the finite
extinction bound to the complementary samples. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Competing.Memory Function
namespace Competing.Calendar
variable {n t s r j : ℕ} {P : Layout n} {w δ ε : ℚ} {θ : Trim n} {v : Values n} {q : ℝ}

theorem le_some_parent (ht : span n ≤ t) (v : ℕ → ℝ) :
    ∃ u, Parent n t u ∧ v u ≤ mean n v t := by
  obtain ⟨k,hk,he⟩ := exists_min_image (samples n) (fun k => v (back t k))
    (card_pos.mp (by rw [sample_count];decide))
  refine ⟨_,back_parent ht hk,le_mean ht fun u hu => ?_⟩
  obtain ⟨j,hj,rfl⟩ := parent_step hu
  exact he j hj

theorem read_open {x} (h : 0 < read x) (h' : read x < 1) : read x = x := by
  unfold read clip at *
  rw [min_eq_right ((min_lt_iff.mp h').resolve_left (lt_irrefl _)).le,
    max_eq_left (((lt_max_iff.mp (lt_min_iff.mp h).2).resolve_right (lt_irrefl _)).le)]

def lateMark (n : ℕ) (w : ℚ) := settledDay n w + period n
theorem mark_bounds (n w) : steady n + span n ≤ lateMark n w := by
  unfold lateMark steady settledDay after;omega

namespace Scene
variable {X : Type} [Fintype X] {C : Circuit X} {a : X}
  {θ : Trim C.n} {v : Values C.n} {x u : Space C.n} {i : Fin C.n}
  (R : Scene C.layout w δ ε θ v q)

variable (ha : C.Response a)
include ha


theorem alone (hx : x ∈ R.S) (ht : lateMark C.n w ≤ t) (hh : R.Live t) :
    -R.Y x t = (1+2*(δ:ℝ))*mean C.n (R.V x) t - ((δ:ℝ)-R.β) := by
  unfold lateMark at ht
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le' (show period C.n ≤ t by omega)
  have hv := R.live_next.mp hh
  rw [R.marker ha.valid hx (by omega) hv,R.quiet ha hx hv];ring

theorem affine (hx : x ∈ R.S) (ht : lateMark C.n w ≤ t) (hh : R.Live t)
    (hv : R.V x t < 1) :
    R.V x t = (1+2*(δ:ℝ))*mean C.n (R.V x) t - ((δ:ℝ)-R.β) :=
  (read_open (show 0 < R.V x t by linarith [hh x hx]) hv).trans (R.alone ha hx ht hh)

theorem warm (hx : x ∈ R.S) (hs : lateMark C.n w ≤ s)
    (hv : 65/100 ≤ R.V x s) (ht : s ≤ t) (he : t ≡ s [MOD period C.n]) :
    6/10 ≤ mean C.n (R.V x) t ∧ 6/10 ≤ R.V x t := by
  have h0 := (mark_bounds C.n w).trans hs
  have h := R.track hx t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    have hm : 6/10 ≤ mean C.n (R.V x) t := by
      refine le_mean (by omega) fun r hr => ?_
      have hr' := hr.same.trans he
      have hl := hr.lt
      have hn := hr.near'
      rcases le_or_gt s r with hsr|hsr
      · exact (ih r hl hsr hr' (R.track hx r)).2
      have h' := h.nearby R.tuned.stable (r := s)
        (by unfold steady margin at h0;omega) ht (by linarith [h.threshold R.tuned.stable])
        (t := r) (by omega) (by omega) hl.le hr'
      linarith [(abs_le.mp h').1]
    refine ⟨hm,?_⟩
    by_contra! hz
    have hh := (R.live_iff he).mpr (R.live hx (t := s) (by linarith))
    have h1 := R.affine ha hx (hs.trans ht) hh (by linarith)
    linarith only [h1,hz,hm,mul_le_mul_of_nonneg_left hm R.delta.le,R.par.1,R.delta]

theorem full (hx : x ∈ R.S) (hv : 65/100 ≤ R.V x s) (hu : u ∈ R.S)
    (he : t ≡ s [MOD period C.n]) : R.V u t = 1 := by
  obtain ⟨b,hb,hb'⟩ := lateDate C.n s (lateMark C.n w)
  obtain ⟨z,hz,hz'⟩ := R.align_v hx hb'.symm
  obtain ⟨y,hy,hy'⟩ := R.align_v hu (he.trans hb'.symm)
  rw [← hy']
  refine le_antisymm (R.unit ..).2 ?_
  obtain ⟨m,hm⟩ := exists_nat_gt (1/((δ:ℝ)/10))
  have hδ : 0 < (δ:ℝ)/10 := by linarith [R.delta]
  have hd := (div_lt_iff₀ hδ).mp hm
  refine R.comp.trap_high (K := m*blockLen C.n) R.cf (R.cv b) (by norm_num : (65:ℝ)/100 < 1)
    ?_ hz (hv.trans_eq hz'.symm) hy
  intro z' hz' h k hk
  rw [R.advance_v]
  have h1 := hk.trans (Nat.le_mul_of_pos_left _ (length_pos C.n))
  refine sub_nonpos.mp (extinct (v := fun i => 1-R.V z' i) hδ hd (Nat.add_le_add_left h1 b)
    (fun i _ _ => sub_le_self _ (R.unit ..).1) ?_)
  intro i hi _ hi' hlo
  have hi'' := hi'.trans (plusPeriods ..)
  have hh := (R.live_iff hi'').mpr (R.live hz' (t := b) (by linarith))
  have hm := (R.warm ha hz' hb h hi hi'').1
  have h2 := R.affine ha hz' (hb.trans hi) hh (sub_pos.mp hlo)
  obtain ⟨r,hr,hr'⟩ := le_some_parent (show span C.n ≤ i by
    have := mark_bounds C.n w;omega) (R.V z')
  refine ⟨r,hr,?_⟩
  linarith only [hm,h2,hr',mul_le_mul_of_nonneg_left hm R.delta.le,R.par.1,R.delta]

end Scene
end Competing.Calendar
