module
public import Solutions.Passage.Orbits

/-! Cut inequalities for the minimum tree weights. After adjoining one
edge from the root, break the resulting cycle at any selected vertex. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Function Finset
open scoped Classical
namespace Competing

theorem reach_redirect {X : Type*} {f g : X → X} {x y r s : X}
    (hg : ∀ z, z ≠ r → z ≠ s → g z = f z)
    (hr : f r = r) (hs : s ≠ r) (he : g r = y)
    (hy : ∃ n, f^[n] y = s) (hx : ∃ n, f^[n] x = r) : ∃ n, g^[n] x = s := by
  have step (z) (h : g z = f z) (ht : ∃ n, g^[n] (f z) = s) : ∃ n, g^[n] z = s := by
    obtain ⟨n,hn⟩ := ht
    exact ⟨n+1,by rw [iterate_succ_apply,h,hn]⟩
  have hp (z) (n : ℕ) (h : f^[n] z = s) : ∃ n, g^[n] z = s := by
    induction n generalizing z with
    | zero => exact ⟨0,h⟩
    | succ n ih =>
      by_cases hzs : z = s
      · exact ⟨0,hzs⟩
      have hzr : z ≠ r := by
        rintro rfl
        exact hs (h.symm.trans (iterate_fixed hr _))
      exact step z (hg z hzr hzs) (ih _ (by rwa [iterate_succ_apply] at h))
  obtain ⟨n,hn⟩ := hy
  obtain ⟨m,hm⟩ := hp y n hn
  have base : ∃ k, g^[k] r = s := ⟨m+1,by rw [iterate_succ_apply,he,hm]⟩
  obtain ⟨k,hk⟩ := hx
  induction k generalizing x with
  | zero => exact (show x = r from hk).symm ▸ base
  | succ k ih =>
    by_cases hxr : x = r
    · rwa [hxr]
    by_cases hxs : x = s
    · exact ⟨0,hxs⟩
    exact step x (hg x hxr hxs) (ih (by rwa [iterate_succ_apply] at hk))

theorem reach_cross {X : Type*} {S : Finset X} {f : X → X} {x y : X}
    (hf : ∀ z ∈ S, f z ∈ S) (hx : x ∈ S) {n : ℕ} (he : f^[n] x = y)
    (p : X → Prop) (hp : ¬ p x) (hy : p y) :
    ∃ s ∈ S, ¬ p s ∧ p (f s) ∧ ∃ m, f^[m] x = s := by
  induction n generalizing x with
  | zero => exact (hp ((show x = y from he).symm ▸ hy)).elim
  | succ n ih =>
    by_cases h : p (f x)
    · exact ⟨x,hx,hp,h,0,rfl⟩
    rw [iterate_succ_apply] at he
    obtain ⟨s,hs,hn,hg,m,hm⟩ := ih (hf x hx) he h
    exact ⟨s,hs,hn,hg,m+1,by rwa [iterate_succ_apply]⟩

namespace Arm
variable {d : ℕ} {D : Arm d} {q : ℝ} {E F : Orbit d}

theorem orbit.arc_eq (h : D.orbit q E) (hD : D.Stochastic) (hP : D.positive)
    (F : Orbit d) : D.arc q E F = D.between q E F := by
  unfold arc
  split
  · subst F
    obtain ⟨x,hx⟩ := h.nonempty
    rw [h.between_eq h hD hP hx hx,h.zero hD hP hx hx]
  · rfl

theorem tree_full {S : Finset (Orbit d)} {f : Orbit d → Orbit d} (hE : E ∈ S) (he : f E = E) :
    (∑ i ∈ S.erase E, D.arc q i (f i)) = ∑ i ∈ S, D.arc q i (f i) := by
  conv_rhs => rw [← add_sum_erase S _ hE]
  simp [he,arc]

theorem tree_swap (h : D.finiteChain q) (hD : D.Stochastic)
    {S : Finset (Orbit d)} {f : Orbit d → Orbit d}
    (hS : ∀ i, i ∈ S ↔ D.orbit q i) (hE : E ∈ S) (hF : F ∈ S) (he : f E = E)
    (hf : ∀ i ∈ S, f i ∈ S ∧ ∃ n, f^[n] i = E)
    (hc : D.tree q E = ∑ i ∈ S.erase E, D.arc q i (f i))
    {i} (hi : i ∈ S) (hne : i ≠ E) (hi' : ∃ n, f^[n] F = i) :
    D.u q i + D.arc q i (f i) ≤ D.u q E + D.arc q E F := by
  let g := fun j => if j = i then i else if j = E then F else f j
  have ge : g E = F := by simp [g,hne.symm]
  have gi : g i = i := by simp [g]
  have gh (j) (hj : j ≠ E) (hj' : j ≠ i) : g j = f j := by simp [g,hj,hj']
  have hv : D.tree q i ≤ ∑ j ∈ S, D.arc q j (g j) := by
    refine (tree_min h hD ((hS _).mp hi)).2
      ⟨S,g,hS,hi,gi,fun j hj => ⟨?_,reach_redirect gh he hne ge hi' (hf _ hj).2⟩,
        (tree_full hi gi).symm⟩
    unfold g
    split
    · exact hi
    split
    · exact hF
    exact (hf _ hj).1
  have ha : (∑ j ∈ S, (D.arc q j (g j) + if j = i then D.arc q i (f i) else 0)) =
      ∑ j ∈ S, (D.arc q j (f j) + if j = E then D.arc q E F else 0) := by
    refine sum_congr rfl fun j _ => ?_
    by_cases hj : j = i
    · simp [hj,gi,hne,arc]
    by_cases h' : j = E
    · simp [h',ge,he,hne.symm,arc]
    simp [hj,h',gh j h' hj]
  rw [sum_add_distrib,sum_add_distrib,sum_ite_eq',sum_ite_eq',ite_eq_left hi,ite_eq_left hE] at ha
  rw [tree_full hE he] at hc
  unfold u
  linarith

theorem tree_cut (h : D.finiteChain q) (hD : D.Stochastic) (hP : D.positive)
    (hE : D.orbit q E) (hF : D.orbit q F)
    (p : Orbit d → Prop) (he : p E) (hf : ¬ p F) :
    ∃ i j, D.orbit q i ∧ D.orbit q j ∧ ¬ p i ∧ p j ∧
      D.u q i + D.between q i j ≤ D.u q E + D.between q E F := by
  obtain ⟨S,f,hS,hm,hh,ha,hc⟩ := (tree_min h hD hE).1
  have hn := (hS F).mpr hF
  obtain ⟨n,hv⟩ := (ha _ hn).2
  obtain ⟨i,hi,hp,ht,hu⟩ := reach_cross (fun j hj => (ha j hj).1) hn hv p hf he
  have ho := (hS _).mp hi
  have hg := tree_swap h hD hS hm hn hh ha hc hi (by rintro rfl; contradiction) hu
  rw [ho.arc_eq hD hP,hE.arc_eq hD hP] at hg
  exact ⟨i,f i,ho,(hS _).mp (ha _ hi).1,hp,ht,hg⟩

theorem u_diff (h : D.finiteChain q) (hD : D.Stochastic) (hP : D.positive)
    (hE : D.orbit q E) (hF : D.orbit q F) :
    D.u q F ≤ D.u q E + D.between q E F := by
  by_cases he : F = E
  · subst F; exact le_add_of_nonneg_right (between_nonneg hD hP ..)
  obtain ⟨S,f,hS,hm,hh,ha,hc⟩ := (tree_min h hD hE).1
  have hn := (hS F).mpr hF
  have hg := tree_swap h hD hS hm hn hh ha hc hn he ⟨0,rfl⟩
  rw [hF.arc_eq hD hP,hE.arc_eq hD hP] at hg
  exact (le_add_of_nonneg_right (between_nonneg hD hP ..)).trans hg

theorem rate_le (h : D.finiteChain q) (hD : D.Stochastic) (hE : D.orbit q E) (y : V d) :
    D.rate q y ≤ D.u q E + D.between q E {y} := by
  obtain ⟨F,hF,hl⟩ := finite_min (h.orbits hD) ⟨E,hE⟩ (fun F => D.u q F + D.between q F {y})
  exact hl.csInf_eq.trans_le (hl.2 ⟨E,hE,rfl⟩)

theorem orbit.rate_eq (hE : D.orbit q E) (h : D.finiteChain q) (hD : D.Stochastic)
    (hP : D.positive) {y} (hy : y ∈ E) : D.rate q y = D.u q E := by
  have hs := hE.simplex hD hy
  refine le_antisymm ?_ ?_
  · simpa only [hE.from_eq hD hP hy hs,hE.zero hD hP hy hy,add_zero] using rate_le h hD hE y
  obtain ⟨F,hF,hf⟩ := rate_min h hD ⟨_,hE⟩ y
  obtain ⟨x,hx⟩ := hF.nonempty
  rw [hf,hF.from_eq hD hP hx hs,← hF.between_eq hE hD hP hx hy]
  exact u_diff h hD hP hF hE

theorem between_triangle {G : Orbit d} (hD : D.Stochastic) (hP : D.positive)
    (hE : D.orbit q E) (hF : D.orbit q F) (hG : D.orbit q G) :
    D.between q E G ≤ D.between q E F + D.between q F G := by
  obtain ⟨x,hx⟩ := hE.nonempty
  obtain ⟨y,hy⟩ := hF.nonempty
  obtain ⟨z,hz⟩ := hG.nonempty
  rw [hE.between_eq hG hD hP hx hz,hE.between_eq hF hD hP hx hy,hF.between_eq hG hD hP hy hz]
  exact passage_triangle hD hP _ (hE.simplex hD hx) (hF.simplex hD hy) (hG.simplex hD hz)

theorem minimizing.reverse (hE : D.minimizing q E) (h : D.finiteChain q) (hD : D.Stochastic)
    (hP : D.positive) (hF : D.orbit q F) (he : D.between q E F = 0) :
    D.between q F E = 0 := by
  by_contra hf
  obtain ⟨x,hx⟩ := hE.1.nonempty
  have hz : D.between q E E = 0 := (hE.1.between_eq hE.1 hD hP hx hx).trans
    (hE.1.zero hD hP hx hx)
  obtain ⟨i,j,hi,hj,hp,hv,hg⟩ := tree_cut h hD hP hE.1 hF
    (fun i => D.between q i E = 0) hz hf
  apply hp
  refine le_antisymm ?_ (between_nonneg hD hP ..)
  have hh := between_triangle hD hP hi hj hE.1
  linarith [hE.2,u_nonneg h hD hi]

end Arm
end Competing
