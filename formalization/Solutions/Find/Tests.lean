module
public import Solutions.Find.Center

/-! Arithmetic tests for variable pulse lengths, radii and band
exponents. Quantify over every intermediate date of the pulse. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace Competing
open Alg
variable {X U : Type} [Primcodable U] {u : X → U}
namespace Alg

variable {d : ℕ} {y : X → V d} {q : X → ℝ} {A : X → RationalArm d}

theorem VR.ranked (hy : VR u y) (hq : QR u q) (r : State d → ℕ) (i) :
    QR u (fun x => Competing.ranked r (q x) (y x) i) := by
  refine (hy.get (i := fun _ => i) (PR.const _)).min ((hq.minus
    (QR.fsum _ fun j => hy.get (i := fun _ => j) (PR.const _))).max QR.zero)

theorem VR.action (hy : VR u y) (hq : QR u q) (h : PR u (fun x => (A x).code)) (r) :
    VR u (fun x => (A x).real.rankedMean r (q x) (y x)) := by
  apply VR.fixed
  intro j
  simp only [Arm.ranked_test]
  apply QR.fsum
  intro i
  have hr := hy.ranked hq r i
  have ht (a : Bool) := h.transition (PR.const a) (i := fun _ => i) (PR.const _)
    (j := fun _ => j) (PR.const _)
  exact (((hy.get (i := fun _ => i) (PR.const _)).minus hr).mul (ht false).qr).add
    (hr.mul (ht true).qr)

end Alg
namespace Calendar
variable {d n : ℕ} {A : X → RationalArm d} {y p : X → V d}
  {k : X → ℕ} {a e ε : X → ℚ} {w δ : ℚ}

theorem Kick.guard_test (h : PR u (fun x => (A x).code)) (hy : VR u y) (hp : VR u p)
    (ha : PR u a) (hk : PR u k) (he : PR u e) (r i) :
    Test u (fun x => Guard (A x).real r i (y x) (p x) (a x) (k x) (e x)) := by
  have hq : QR u (fun _ => 1/2) := QR.one.div QR.two
  have hz := hy.action hq h r
  have hc : QR u (fun x => (cushion d (k x):ℝ)) := by
    have hh := ((PR.const (gain d): PR u _).rat.qpow (hk.nadd (PR.const 1))).add (PR.const 2)
    exact hh.qr.congr fun _ => by simp [cushion]
  have hl : QR u (fun _ => 4*(d:ℝ)+8) :=
    (QR.four.mul (numeral d)).add (by simpa using numeral (u := u) 8)
  refine ((PR.const 0).lt he).and ((((PR.const 2).mul he).lt ha).and
    (((hl.mul he.qr).lt ((hy.ranked hq r i).minus
      (hy.alloc hq (i := fun _ => i) (PR.const _))).abs).and
    (((((hz.iter hq h hk).tv hp).add (hc.mul he.qr)).lt ha.qr).and ?_)))
  have hh : Test u (fun x => ∀ j : Fin (k x+1),
      (cushion d (k x):ℝ)*e x < tv (post (A x).real r (1/2) (y x) j.val) (y x)) := by
    apply (hk.nadd (PR.const 1)).enumFin.all
    intro Y V _ v s j hs hj
    exact ((hc.mul he.qr).sub s hs).lt
      ((((hz.sub s hs).iter (hq.sub s hs) (h.sub s hs) hj).tv (hy.sub s hs)))
  exact hh.congr fun x => ⟨fun g j hj => g ⟨j,hj⟩,fun g j => g j.val j.isLt⟩

theorem distance_pr (w) (he : PR u ε) (hk : PR u k) :
    PR u (fun x => distance w (ε x) (k x)) :=
  (he.mul (PR.const _)).div ((PR.const _).qpow hk)

theorem inside_test (n w δ) (hr : PR u ε) (hk : PR u k) (he : PR u e) :
    Test u (fun x => Inside n w δ (ε x) (e x) (k x)) := by
  have hd := distance_pr w hr hk
  exact (hd.lt (PR.const _)).and ((((PR.const w).div ((PR.const 2).qpow hk)).lt
    (PR.const _)).and ((((PR.const _).mul hd).le (hr.mul (PR.const δ))).and
      (((PR.const _).mul hd).le he)))

theorem sizeBall_pr (n δ) (he : PR u ε) : PR u (fun x => sizeBall n (ε x) δ) :=
  (he.mul (PR.const δ)).div (PR.const _)

end Calendar
end Competing
