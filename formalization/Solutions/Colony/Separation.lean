module
public import Solutions.Colony.Run
public import Solutions.Window.Device

/-! The finite isolated crossing comparison, uniformly in test length.
The same inequality applies to complementary quotas and to distinct
quotas on common multiples. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing

open Memory Memory.Node
namespace Colony
variable {m p N K L t u : ℕ}

open Real
variable {P : Plan m p} {R : ℕ → Prop} (x : Row m p N) (a b : ℕ)

def crossing (P : Plan m p) (R : ℕ → Prop) (K : ℕ) (e : Scroll m p N) :=
  ∃ t, a ≤ t ∧ t < b ∧ R t ∧ rise (walk P (policy R a false K) x e t) K

def descent (P : Plan m p) (R : ℕ → Prop) (K : ℕ) (e : Scroll m p N) :=
  ∃ t, a ≤ t ∧ t < b ∧ R t ∧ fall (walk P (policy R a true K) x e t) K

theorem Isolated.more (h : Isolated P R) {s : Finset (Fin N)}
    (hk : K+2*s.card ≤ L) {e f : Scroll m p N} (he : ∀ i ∉ s, e i = f i)
    (hp : crossing x a b P R K e) : crossing x a b P R L f := by
  obtain ⟨t,ht,hu,hr,hs⟩ := hp
  exact ⟨t,ht,hu,hr,(h.compare (by omega : K+s.card ≤ L) he x t).hit hr hk hs⟩

theorem Isolated.strict (h : Isolated P R)
    (μ : Fin N → Chance (ℕ → Draw m p)) (z : Scroll m p N)
    {θ c : ℝ} (hθ : 0 < θ) (ht : θ ≤ 1) (hn : 2 ≤ θ*N)
    (hk : (K:ℝ)+2*(θ*N) ≤ L) (hc : 0 ≤ c)
    (hr : (Chance.over μ univ z).pr (crossing x a b P R L) ≤ exp (-c*N)) :
    (Chance.over μ univ z).pr (crossing x a b P R K) ≤
    (Chance.over μ univ z).pr (crossing x a b P R L) * exp (-(θ*c/3)*N) := by
  refine Chance.strict μ z hθ ht hn hc (fun s hs y w hy he => h.more x a b ?_ he hy) hr
  exact_mod_cast (show (K:ℝ)+2*s.card ≤ L by linarith)

open Calendar
variable {n : ℕ} {B : Board n} {ε : ℚ} {θ : Trim n}

def residue (n d t : ℕ) := t ≡ d [MOD period n]

theorem aligned {d : ℕ} {k : Step n} (h : residue n d t) (h' : residue n d (t+(k.val+1))) :
    Calendar.residue k = 0 := by
  have hs := h'.trans h.symm
  change k.val+1 ≡ 0 [MOD period n]
  exact Nat.ModEq.add_left_cancel' t (by simpa only [add_zero] using hs)

theorem control_lag (B : Board n)
    (i : Pos n) (hi : ref i = false) (k : Step n) (hk : Calendar.residue k = 0) :
    B.line i k = if k ∈ samples n then -B.α else 0 := by
  rw [Board.line,ite_eq_right (by simp [hi]),Schedule.slope,hk,mode_marker,Schedule.off]

theorem isolated (h : B.Built ε θ) (d : ℕ) : Isolated (B.table.make ε θ) (residue n d) := by
  refine ⟨h.slow.survive,fun t ht i hi k hk => ?_⟩
  change B.line i k ≤ 0
  rw [control_lag B i hi k (aligned ht hk)]
  split
  · exact neg_nonpos.mpr h.valid.small.alpha.1.le
  exact le_rfl

end Colony
end Competing
