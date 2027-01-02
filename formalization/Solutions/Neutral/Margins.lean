module
public import Solutions.Neutral.Curvature

/-! The paper's scale inequalities imply the deterministic margins in
the crossing neighborhood, uniformly on the outer quota band. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace Competing
open Capacity Candidate
variable {d : ℕ} {C : Construction d} {Q : FinChain (State d)} {n : ℕ} {ε δ q : ℝ}

structure Band (C : Construction d) (ε δ : ℝ) : Prop where
  pos : 0 < ε
  small : 64*ε < 1
  width : 0 < δ
  narrow : δ < 1/10000
  center : C.a = 1/2 + ε*δ
  first : before C.π C.D₀ + 8*ε ≤ C.a
  last : C.a + ε/5 ≤ through C.π C.C₁
  quotas : ∀ q ∈ C.J.closed, 1/2 ≤ q ∧ q ≤ 1/2 + ε*δ/20
  thin : (C.radius:ℝ) ≤ ε*δ/2

namespace Band
variable (s : Band C ε δ)
include s

theorem size : 0 < ε*δ ∧ ε*δ < ε/10000 :=
  ⟨mul_pos s.pos s.width,by linarith [mul_lt_mul_of_pos_left s.narrow s.pos]⟩

theorem level (hq : q ∈ C.J.closed) : ε*δ/2 < C.a-q ∧ C.a-q ≤ ε*δ := by
  constructor <;> linarith [s.size.1,s.center,(s.quotas q hq).1,(s.quotas q hq).2]

theorem split (hq : q ∈ C.J.closed) :
    before C.π C.D₀ + C.radius < q ∧ q + C.radius < C.a := by
  obtain ⟨h1,h2⟩ := s.level hq
  constructor <;> linarith [s.thin,s.first,s.size.2,s.pos]

theorem radius (hq : q ∈ C.J.closed) :
    C.a-q ≤ (1+ε)*(C.a-q) ∧ (1+ε)*(C.a-q) ≤ 2*ε*δ := by
  have hv := (s.level hq).2
  have hh := (half_pos s.size.1).trans (s.level hq).1
  exact ⟨le_mul_of_one_le_left hh.le (by linarith [s.pos]),
    (mul_le_mul (by linarith [s.small] : 1+ε ≤ 2) hv hh.le (by norm_num)).trans_eq (by ring)⟩

theorem outside (hq : q ∈ C.J.closed) :
    C.capRate q + ε*(ε*δ/2)^2 ≤ 2*((1+ε)*(C.a-q))^2 := by
  have he := s.pos
  obtain ⟨hl,hu⟩ := s.level hq
  have h1 : C.capRate q ≤ 2*(1+ε)*(C.a-q)^2 :=
    quadratic he s.small.le (s.quotas _ hq).1 (by linarith [s.size.1])
      (by linarith [s.center,s.size.2])
  have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (half_pos s.size.1).le hl.le 2) he.le
  linarith [mul_nonneg he.le (sq_nonneg (C.a-q)),mul_nonneg (sq_nonneg ε) (sq_nonneg (C.a-q))]

theorem inner (h : Anchor C Q n (1-64*ε)) (hq : q ∈ C.J.closed) {x}
    (hx : x ∈ ball C.π ((1+ε)*(C.a-q))) :
    tv (Q.clone.fluid q x) C.π + need C q x + ε*(ε*δ/2)^2 ≤ C.a - q := by
  have he := s.pos
  obtain ⟨hl,hu⟩ := s.level hq
  have hp := (half_pos s.size.1).trans hl
  have h1 := h.minor.contract hx.1 h.simplex
  rw [h.fixed] at h1
  have h2 : C.a - through x C.D₀ ≤ tv x C.π := by
    rw [tv_symm];exact h.simplex.through_tv hx.1 _
  have h3 : need C q x ≤ ε*(C.a-q) := max_le (by linarith [hx.2]) (mul_pos he hp).le
  have h4 : (ε*δ/2)^2 ≤ C.a-q :=
    (sq_le (half_pos s.size.1).le (by linarith [s.size.2,s.small])).trans hl.le
  have h5 := h1.trans (mul_le_mul_of_nonneg_left hx.2 (by linarith [s.small] : 0 ≤ 1-64*ε))
  rw [FinChain.clone_mean]
  linarith [mul_le_mul_of_nonneg_left h4 he.le,mul_pos he hp,mul_nonneg (sq_nonneg ε) hp.le]

theorem zone (h : Anchor C Q n (1-64*ε)) (hp : prices C) (hr : regions C)
    (ht : (C.triggerRadius : ℝ) + 2*ε*δ < tv (realVec C.center) C.π) :
    Zone C Q n (fun q => (1+ε)*(C.a-q)) (ε*(ε*δ/2)^2) := by
  have hv := mul_pos s.pos (pow_pos (half_pos s.size.1) 2)
  refine ⟨h.good,hp,hr,h.band,h.full,h.rows,h.length,h.reset,hv,fun q hq => ?_⟩
  obtain ⟨h1,h2⟩ := s.radius hq
  have hl := s.level hq
  refine ⟨h1,s.thin.trans (hl.1.le.trans h1),?_,?_,?_,s.outside hq,fun _ hx => s.inner h hq hx⟩
  · linarith [s.first,hl.2,s.size.2,s.pos]
  · linarith [s.last,hl.1,s.size.2,s.pos]
  linarith

end Band
end Competing
