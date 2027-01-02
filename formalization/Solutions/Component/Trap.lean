module
public import Solutions.Component.Barrier

/-! Eventual trapping with a uniform finite delay. A tilted minimum
over finitely many future dates gives a strict one-step threshold. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology Function Finset
namespace Competing.Component
variable {d : ℕ} {f : V d → V d} {S : Set (V d)} {u v : V d}
  {g : V d → ℝ} {a b : ℝ} {K : ℕ} (H : Component f S)
include H

theorem surj : Set.SurjOn f S S := fun _ hv => H.onto hv

theorem trap (hf : Continuous f) (hg : Continuous g) (hba : b < a)
    (hb : ∀ z ∈ S, g z ≤ a → ∀ i ≥ K, g (f^[i] z) ≤ b)
    (hu : u ∈ S) (ha : g u ≤ a) (hv : v ∈ S) : g v ≤ b := by
  let w := (a-b) / ((K:ℝ)+1)
  have hw : 0 < w := div_pos (sub_pos.mpr hba) (by positivity)
  have hw' : b + K*w < a := by
    have hh : ((K:ℝ)+1)*w = a-b := mul_div_cancel₀ _ (by positivity)
    linarith
  let A := range (K+1)
  have h0 : 0 ∈ A := mem_range.mpr (by omega)
  have hn : A.Nonempty := ⟨0,h0⟩
  let F (i : ℕ) (x : V d) := g (f^[i] x) + i*w
  let G (x) := A.inf' hn fun i => F i x
  have hc : Continuous G := by
    have h' := Continuous.finset_inf' (f := F) hn fun i _ =>
      (hg.comp (hf.iterate i)).add continuous_const
    simpa only [show G = A.inf' hn F by ext x;rw [Finset.inf'_apply]] using h'
  have hi (z : V d) (hz : z ∈ S) (h : G z ≤ a) : G (f z) < a := by
    obtain ⟨i,_,he⟩ := exists_mem_eq_inf' hn (fun i => F i z)
    rw [show G z = F i z from he] at h
    cases i with
    | zero =>
      have hj : g z ≤ a := by simpa [F] using h
      refine (inf'_le (fun i => F i (f z)) (show K ∈ A from mem_range.mpr (by omega))).trans_lt ?_
      unfold F
      rw [← iterate_succ_apply]
      exact (add_le_add_left (hb z hz hj (K+1) (by omega)) _).trans_lt hw'
    | succ j =>
      rename_i hj
      refine (inf'_le (fun i => F i (f z)) (show j ∈ A from mem_range.mpr
        ((Nat.lt_succ_self j).trans (mem_range.mp hj)))).trans_lt ?_
      unfold F at *
      rw [iterate_succ_apply,Nat.cast_succ] at h
      linarith
  have hu' : G u ≤ a := (inf'_le (fun i => F i u) h0).trans (by simpa [F])
  obtain ⟨z,hz,rfl⟩ := H.surj.iterate (K+K) hv
  have h := H.below hc hi hu hu' hz
  obtain ⟨j,hj,he⟩ := exists_mem_eq_inf' hn (fun i => F i z)
  rw [show G z = F j z from he] at h
  have hj' : j < K+1 := mem_range.mp hj
  rw [show K+K = (K+K-j)+j by omega,iterate_add_apply]
  exact hb _ (H.maps.iterate j hz) ((le_add_of_nonneg_right
    (mul_nonneg (Nat.cast_nonneg _) hw.le)).trans h) _ (by omega)

theorem trap_high (hf : Continuous f) (hg : Continuous g) (hab : a < b)
    (hb : ∀ z ∈ S, a ≤ g z → ∀ i ≥ K, b ≤ g (f^[i] z))
    (hu : u ∈ S) (ha : a ≤ g u) (hv : v ∈ S) : b ≤ g v :=
  neg_le_neg_iff.mp (H.trap (K := K) hf hg.neg (neg_lt_neg hab)
    (fun z hz hh i h' => neg_le_neg (hb z hz (neg_le_neg_iff.mp hh) i h')) hu (neg_le_neg ha) hv)

end Competing.Component
