module
public import Solutions.Colony.Path

/-! The exact complementary law for zero-start ascent and full-start
descent, with no estimate on the number of dates. The probability of
primary descent is then bounded using the same higher-quota test. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing

open Memory Memory.Node
namespace Colony
variable {m p N K L t u : ℕ}

variable {P : Plan m p} (h : P.Admissible) {R : ℕ → Prop}
    {x y : Row m p N} {a b : ℕ}

def challenge (P : Plan m p) (R : ℕ → Prop) (K : ℕ) (y : Row m p N)
    (a b : ℕ) (z : Film m p N) := descent y a b P R K (transpose z)

theorem past_hit (f : Row m p N → Prop) (a b : ℕ) (R : ℕ → Prop) :
    Chance.past (b+1) (fun w : Path m p N =>
      Chance.ind (∃ t, a ≤ t ∧ t < b ∧ R t ∧ f (w t))) := by
  intro u v he
  apply congrArg Chance.ind
  apply propext
  exact exists_congr fun t => and_congr_right fun _ => and_congr_right fun ht =>
    by rw [he t (by omega)]

theorem reflection (hc : Consistent P R) (hi : Paired R 0 x y)
    (hk : K+L=N) (hb : b ≤ u) :
    (reel h N u).pr (test x P R a b K) = (reel h N u).pr (challenge P R L y a b) := by
  refine histories h (a := policy R a false K) (b := policy R a true L) hi hb
    (fun _ _ _ hp => hp.step h hc hk a)
    (past_hit (fun z => rise z K) a b R) (past_hit (fun z => fall z L) a b R) ?_
  intro v w hw
  refine congrArg Chance.ind (propext (exists_congr fun t =>
    and_congr_right fun _ => and_congr_right fun ht => ?_))
  exact (hw t ht.le).iff hk

theorem primary (hi : Isolated P R) (hc : Consistent P R)
    (hk : K + L = N) {θ c : ℝ} (hθ : 0 < θ) (ht : θ ≤ 1) (hn : 2 ≤ θ*N)
    (hd : (K:ℝ)+2*(θ*N) ≤ L) (he : 0 ≤ c)
    (hr : (reel h N b).pr (test (fun _ => pool false) P R a b L) ≤ Real.exp (-c*N)) :
    (reel h N b).pr (challenge P R L (fun _ => pool true) a b) ≤
    (reel h N b).pr (test (fun _ => pool false) P R a b L) * Real.exp (-(θ*c/3)*N) := by
  exact (reflection h (a := a) (b := b) hc (Paired.initial _ _ false) hk le_rfl).symm.trans_le
    (strict h _ hi hθ ht hn hd he hr)

end Colony
end Competing
