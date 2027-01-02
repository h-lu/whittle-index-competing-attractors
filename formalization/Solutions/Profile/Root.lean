module
public import Solutions.Profile.Intervals
public import Solutions.Profile.Shape

/-! Approximate the positive width using comparisons of rational squares.
The finite upper bound is fixed by the given covariance. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology
open scoped Classical
namespace Competing
namespace Alg

theorem root_floor {r : ℝ} (hr : 0 ≤ r) (hq : ∃ q : ℚ, r^2 = q) :
    Primrec (fun n : ℕ => ⌊r*n⌋₊) := by
  obtain ⟨q,hq⟩ := hq
  obtain ⟨M,hM⟩ := exists_nat_gt r
  have a := PR.input (id : ℕ × ℕ → _)
  have hh := a.snd.nr.square.le (((PR.const q).qr).mul a.fst.nr.square)
  obtain ⟨P,hP,h⟩ := hh
  have he (n m : ℕ) : P (n,m) ↔ (m:ℝ) ≤ r*n := by
    rw [← sq_le_sq₀ (Nat.cast_nonneg m) (mul_nonneg hr (Nat.cast_nonneg n)),mul_pow,hq]
    exact h (n,m)
  have hp : PrimrecRel (fun n m => P (n,m)) := hP
  refine (Primrec.nat_findGreatest (Primrec.nat_mul.comp (Primrec.const M) Primrec.id)
    hp).of_eq ?_
  intro n
  apply Nat.findGreatest_eq_iff.mpr
  refine ⟨Nat.floor_le_of_le ?_,fun _ => (he _ _).mpr (Nat.floor_le (by positivity)),?_⟩
  · rw [Nat.cast_mul];exact mul_le_mul_of_nonneg_right hM.le (by positivity)
  exact fun m hm _ h' => hm.not_ge (Nat.le_floor ((he _ _).mp h'))

variable {X U : Type} [Primcodable U] {u : X → U}

theorem Approx.root {r : ℝ} (hr : 0 ≤ r) (hq : ∃ q : ℚ, r^2 = q) :
    Approx u (fun _ => r) := by
  have hn := (PR.input (pairInput (W := ℕ) u)).snd.nadd (.const 1)
  refine ⟨_,_,(hn.map (root_floor hr hq)).nr.div hn.nr,QR.one.div hn.nr,?_,?_⟩
  · rintro ⟨x,n⟩
    dsimp only [pairInput]
    have h1 := Nat.floor_le (mul_nonneg hr (Nat.cast_nonneg (α := ℝ) (n+1)))
    have h2 := Nat.lt_floor_add_one (r*((n+1:ℕ):ℝ))
    have hv : (0:ℝ) < (↑(n+1:ℕ):ℝ) := by positivity
    rw [le_div_iff₀ hv,← abs_of_pos hv,← abs_mul,abs_of_pos hv,sub_mul,
      div_mul_cancel₀ _ hv.ne']
    exact abs_le.mpr (by constructor <;> linarith)
  intro x
  simpa only [pairInput,Nat.cast_add,Nat.cast_one] using
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

end Alg
namespace Gauss
open Alg
variable {d : ℕ} {C : Construction d} {X U : Type} [Primcodable U] {u : X → U}

theorem exact_shift (C : Construction d) : QR u (fun _ => shift C.sigma) :=
  (((PR.const (C.covariance 1 0)).qr).div (PR.const (C.covariance 0 0)).qr)

theorem approx_width (hs : C.sigma.PosDef) : Approx u (fun _ => width C.sigma) := by
  refine Approx.root (width_pos hs).le ⟨(C.covariance 0 0 * C.covariance 1 1 -
    C.covariance 0 1 * C.covariance 1 0) / (C.covariance 0 0)^2,?_⟩
  rw [width,div_pow,Real.sq_sqrt hs.det_pos.le,Matrix.det_fin_two]
  push_cast
  rfl

end Gauss
end Competing
