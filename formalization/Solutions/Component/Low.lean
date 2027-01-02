module
public import Solutions.Component.Scene

/-! One low sample forces a whole residue to vanish on the component.
All ages here are forward times on a genuine orbit. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Competing.Memory Function
namespace Competing.Calendar
variable {n t s r j : ℕ} {P : Layout n} {w δ ε : ℚ} {θ : Trim n} {v : Values n} {q : ℝ}

theorem plusPeriods (n t k) : t + period n*k ≡ t [MOD period n] := by
  simp [Nat.ModEq]

theorem lateDate (n t a) : ∃ s ≥ a, s ≡ t [MOD period n] :=
  ⟨t+period n*a,(Nat.le_mul_of_pos_left _ (length_pos n)).trans (Nat.le_add_left ..),plusPeriods ..⟩

def steady (n : ℕ) := memory n+3+margin n (count n)

namespace Scene
variable (R : Scene P w δ ε θ v q) {x u : Space n}

theorem ordinary (hx : x ∈ R.S) (ht : memory n+3 ≤ t) :
    Ordinary R.B R.β (R.V x) (R.Y x) t := by
  unfold Ordinary
  rw [R.delay hx ht,sub_self,abs_zero]
  exact div_nonneg R.delta.le (by norm_num)

theorem small (hx : x ∈ R.S) (hs : steady n ≤ s)
    (hv : R.V x s ≤ 35/100) (ht : s ≤ t) (he : t ≡ s [MOD period n]) :
    mean n (R.V x) t ≤ 4/10 ∧ R.V x t ≤ 4/10 := by
  unfold steady at hs
  have h := R.track hx t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    have h0 : memory n+3+span n ≤ t := by unfold margin at hs;omega
    have hm : mean n (R.V x) t ≤ 4/10 := by
      refine mean_le (by omega) fun r hr => ?_
      have hr' := hr.same.trans he
      have hl := hr.lt
      have hn := hr.near'
      rcases le_or_gt s r with hsr|hsr
      · exact (ih r hl hsr hr' (R.track hx r)).2
      by_cases hp : (precision n:ℝ) ≤ R.V x r
      · have h' := h.nearby R.tuned.stable (by unfold margin at hs;omega) hl.le hp
          (t := s) (by omega) (by omega) ht hr'.symm
        linarith [(abs_le.mp h').1]
      linarith [h.threshold R.tuned.stable]
    refine ⟨hm,?_⟩
    rcases le_or_gt (R.V x t) 0 with hz|hz
    · linarith
    have hh := h.descent R.tuned.stable R.built.safe (hs.trans ht) le_rfl hz
      (R.ordinary hx (by omega)) hm
    linarith [h.valid.delta.1]

theorem zero (hx : x ∈ R.S) (hv : R.V x s ≤ 35/100) (hu : u ∈ R.S)
    (he : t ≡ s [MOD period n]) : R.V u t = 0 := by
  obtain ⟨a,ha,ha'⟩ := lateDate n s (steady n)
  obtain ⟨z,hz,hz'⟩ := R.align_v hx ha'.symm
  obtain ⟨y,hy,hy'⟩ := R.align_v hu (he.trans ha'.symm)
  rw [← hy']
  refine le_antisymm ?_ (R.unit _ _).1
  obtain ⟨m,hm⟩ := exists_nat_gt (1/((δ:ℝ)/10))
  have hd := (div_lt_iff₀ (by linarith [R.delta] : 0 < (δ:ℝ)/10)).mp hm
  refine R.comp.trap (K := m*blockLen n) R.cf (R.cv a) (by norm_num : (0:ℝ) < 35/100)
    ?_ hz (hz'.trans_le hv) hy
  intro z' hz' h k hk
  rw [R.advance_v]
  have h1 := hk.trans (Nat.le_mul_of_pos_left _ (length_pos n))
  have h2 := Nat.add_le_add_left h1 a
  refine le_of_eq ((R.track hz' _).gone R.tuned.stable R.built.safe ha hd h2 le_rfl ?_)
  intro i hi _ hi'
  exact ⟨R.ordinary hz' (by unfold steady at ha;omega),
    (R.small hz' ha h hi (hi'.trans (plusPeriods ..))).1⟩

def Live (t : ℕ) := ∀ x ∈ R.S, 35/100 < R.V x t

theorem live (hx : x ∈ R.S) (hv : R.V x t ≠ 0) : R.Live t := by
  intro y hy
  exact lt_of_not_ge fun hh => hv (R.zero hy hh hx Nat.ModEq.rfl)

theorem live_iff (he : s ≡ t [MOD period n]) : R.Live s ↔ R.Live t := by
  constructor
  · intro h y hy
    obtain ⟨z,hz,hz'⟩ := R.align_v hy he.symm
    rw [← hz'];exact h z hz
  intro h y hy
  obtain ⟨z,hz,hz'⟩ := R.align_v hy he
  rw [← hz'];exact h z hz

theorem dead (hh : ¬ R.Live t) (hx : x ∈ R.S) : R.V x t = 0 :=
  of_not_not fun hv => hh (R.live hx hv)

theorem paired (ht : R.Live t) (hs : R.Live s) : t ≡ s [MOD half n] := by
  obtain ⟨x,hx⟩ := R.comp.nonempty
  obtain ⟨a,ha,ha'⟩ := lateDate n t (memory n+3+burn n (count n)+span n)
  obtain ⟨b,hb,hb',hb''⟩ := preceding (by omega : span n ≤ a) s
  have h := R.track hx a
  have ht' := (R.live_iff ha').mpr ht x hx
  have hs' := (R.live_iff hb'').mpr hs x hx
  have hh := h.threshold R.tuned.stable
  refine (shrink ha').symm.trans ((h.paired R.tuned.stable.fine
    (t := a) (u := b) (by omega) (by omega) ?_ ?_ le_rfl hb'.le
    (by linarith) (by linarith)).trans (shrink hb''))
  all_goals unfold window;omega

end Scene
end Competing.Calendar
