module
public import Solutions.Profile.Smooth

/-! Quantitative strict increase. A fixed positive integer bounds the
Lipschitz constants of the profile and of its inverse on the unit interval. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Real Set Filter Topology
open scoped Classical
namespace Competing.Gauss
variable {d : ℕ} {C : Construction d} {u : ℝ}

def grad (C : Construction d) (u : ℝ) :=
  (C.L+1:ℝ) * density C.sigma u / (1+C.L*chance C.sigma u)^2

theorem denom (hs : C.sigma.PosDef) (hu : u ∈ Icc (0:ℝ) 1) :
    1 ≤ 1 + C.L * chance C.sigma u := by
  rw [← formula hs hu]
  exact le_add_of_nonneg_right (mul_nonneg (by positivity) measureReal_nonneg)

theorem grad_pos (hs : C.sigma.PosDef) (hu : u ∈ Icc (0:ℝ) 1) : 0 < grad C u :=
  div_pos (mul_pos (by positivity) (density_pos hs u)) (sq_pos_of_pos (one_pos.trans_le (denom hs hu)))

theorem grad_cont (hs : C.sigma.PosDef) : ContinuousOn (grad C) (Icc 0 1) :=
  (continuousOn_const.mul (density_cont hs).continuousOn).div
    ((continuousOn_const.add (continuousOn_const.mul (chance_cont hs))).pow 2)
    (fun _ hu => (sq_pos_of_pos (one_pos.trans_le (denom hs hu))).ne')

theorem profile_cont (hs : C.sigma.PosDef) : ContinuousOn C.profile (Icc 0 1) := by
  have hh : ContinuousOn C.selectProb (Icc 0 1) :=
    (chance_cont hs).congr (fun _ => formula hs)
  exact (continuousOn_const.mul hh).div (continuousOn_const.add (continuousOn_const.mul hh))
    (fun _ _ => (add_pos_of_pos_of_nonneg one_pos
      (mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg)).ne')

theorem profile_deriv (hs : C.sigma.PosDef) (hu : u ∈ Ioo (0:ℝ) 1) :
    HasDerivAt C.profile (grad C u) u := by
  have hc : HasDerivAt C.selectProb (density C.sigma u) u := by
    apply (chance_deriv hs hu.1).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hu] with v hv
    exact formula hs (Ioo_subset_Icc_self hv)
  have hv := hc.const_mul (C.L+1:ℝ)
  have hw := (hc.const_mul (C.L:ℝ)).const_add 1
  have hn := (one_pos.trans_le (denom hs (Ioo_subset_Icc_self hu))).ne'
  rw [← formula hs (Ioo_subset_Icc_self hu)] at hn
  have he := hv.div hw hn
  unfold Construction.profile grad
  rw [← formula hs (Ioo_subset_Icc_self hu)]
  convert he using 1
  ring

theorem endpoints (hs : C.sigma.PosDef) : C.profile 0 = 0 ∧ C.profile 1 = 1 := by
  constructor
  · simp [Construction.profile,formula hs (left_mem_Icc.mpr zero_le_one),chance_zero]
  simp only [Construction.profile,formula hs (right_mem_Icc.mpr zero_le_one),chance_one,mul_one]
  rw [add_comm,div_self (by positivity)]

def regular (f : ℝ → ℝ) (M : ℕ) :=
  0 < M ∧ ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1,
    |f x - f y| ≤ M*|x-y| ∧ |x-y| ≤ M*|f x-f y|

theorem shape (hs : C.sigma.PosDef) :
    StrictMonoOn C.profile (Icc 0 1) ∧ BijOn C.profile (Icc 0 1) (Icc 0 1) ∧
    ∃ M, regular C.profile M := by
  have hn : (Icc (0:ℝ) 1).Nonempty := nonempty_Icc.mpr zero_le_one
  obtain ⟨a,ha,hl⟩ := isCompact_Icc.exists_isMinOn hn (grad_cont hs)
  obtain ⟨b,hb,hu⟩ := isCompact_Icc.exists_isMaxOn hn (grad_cont hs)
  obtain ⟨M,hM⟩ := exists_nat_gt (max (1/grad C a) (grad C b))
  have h₁ := grad_pos hs ha
  have h₂ := grad_pos hs hb
  obtain ⟨hm₁,hm₂⟩ := max_lt_iff.mp hM
  have h₀ : 0 < (M:ℝ) := h₂.trans hm₂
  have h (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) (y) (hy : y ∈ Icc (0:ℝ) 1) (he : x < y) :
      C.profile x < C.profile y ∧ C.profile y - C.profile x ≤ M*(y-x) ∧
      y-x ≤ M*(C.profile y-C.profile x) := by
    obtain ⟨z,hz,hz'⟩ := exists_hasDerivAt_eq_slope _ _ he
      ((profile_cont hs).mono (Icc_subset_Icc hx.1 hy.2))
      (fun z hz => profile_deriv hs ⟨hx.1.trans_lt hz.1,hz.2.trans_le hy.2⟩)
    have hzz : z ∈ Icc (0:ℝ) 1 := ⟨hx.1.trans hz.1.le,hz.2.le.trans hy.2⟩
    have hv := sub_pos.mpr he
    have ht := (grad_pos hs hzz)
    have hz'' := (eq_div_iff hv.ne').mp hz'
    have h₃ : 1 ≤ M * grad C z := ((div_lt_iff₀ h₁).mp hm₁).le.trans
      (mul_le_mul_of_nonneg_left (hl hzz) h₀.le)
    exact ⟨sub_pos.mp ((mul_pos ht hv).trans_eq hz''),
      hz''.symm.trans_le (mul_le_mul_of_nonneg_right ((hu hzz).trans hm₂.le) hv.le),
      by rw [← hz'',← mul_assoc];exact le_mul_of_one_le_left hv.le h₃⟩
  have hm : StrictMonoOn C.profile (Icc 0 1) := fun x hx y hy hxy => (h x hx y hy hxy).1
  obtain ⟨hzero,hone⟩ := endpoints hs
  refine ⟨hm,⟨?_,hm.injOn,?_⟩,M,Nat.cast_pos.mp h₀,?_⟩
  · intro x hx
    exact ⟨hzero.symm.trans_le (hm.monotoneOn (left_mem_Icc.mpr zero_le_one) hx hx.1),
      (hm.monotoneOn hx (right_mem_Icc.mpr zero_le_one) hx.2).trans_eq hone⟩
  · simpa only [hzero,hone,SurjOn] using intermediate_value_Icc zero_le_one (profile_cont hs)
  intro x hx y hy
  rcases lt_trichotomy x y with hxy|rfl|hxy
  · obtain ⟨hv,hu⟩ := h x hx y hy hxy
    rw [abs_sub_comm,abs_sub_comm x,abs_of_pos (sub_pos.mpr hv),abs_of_pos (sub_pos.mpr hxy)]
    exact hu
  · simp
  obtain ⟨hv,hu⟩ := h y hy x hx hxy
  rw [abs_of_pos (sub_pos.mpr hv),abs_of_pos (sub_pos.mpr hxy)]
  exact hu

end Competing.Gauss
