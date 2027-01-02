module
public import Solutions.Background.Cutoff

/-! Substitution of the actual decisions on a window. The result uses a
fair coin for every label, including the draws subsequently ignored. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing

open Memory Memory.Node Colony
namespace Background
variable {m p N K t u : ℕ} {P : Plan m p}

variable {z : Data m p} {a : ℕ → Bool} {x : ℕ → Node m p}
theorem realize (hx : Follows P z a x) (r : Choices m p)
    (hr : ∀ t, t < p+2 → ∀ i, x t = ctrl i → a t = r t (ctrl i)) :
    residual P r z =
    (readTest (x (p+2)):ℝ) - (∑ k : Age p, (changeAt P k (a (time k)) (x (time k)):ℝ))
      - bit (z (p+1)).2 := by
  let y := path P r z
  let b := fun t => r t (y t)
  have hy : Follows P z b y := fun _ _ => rfl
  have h : Together z z := ⟨fun _ _ => rfl,rfl⟩
  have hh (k : Age p) := h.control hx hy (time k) (earlier k).1
    ((earlier k).2.trans (Nat.le_succ _))
  have hb (k : Age p) (i) (hi : x (time k) = ctrl i) : a (time k) = b (time k) := by
    rw [hr _ (by have := earlier k;omega) _ hi]
    unfold b
    rw [((hh k i).mp hi)]
  have he : above (y (p+2)) = above (x (p+2)) := Bool.eq_iff_iff.mpr ⟨
    h.final hx hy (fun k i hi => by rw [hb k i hi];exact id),
    h.final hy hx (fun k i hi => by rw [hb k i ((hh k i).mpr hi)];exact id)⟩
  rw [residual,read,readTest,readTest,show path P r z (p+2) = _ from rfl,he]
  suffices (∑ k, adjustment P r z k) = ∑ k : Age p, (changeAt P k (a (time k)) (x (time k)):ℝ) by
    rw [this]
  refine sum_congr rfl fun k _ => ?_
  change (changeAt P k (b (time k)) (y (time k)) : ℝ) = _
  by_cases hl : ∃ i, x (time k) = ctrl i
  · obtain ⟨i,hi⟩ := hl
    rw [hb k i hi,hi,(hh k i).mp hi]
  have ho {y : Node m p} (h : ¬∃ i, y = ctrl i) (v : Bool) : changeAt P k v y = 0 := by
    cases y <;> simp [changeAt] at h ⊢
  rw [ho hl,ho (fun ⟨i,hi⟩ => hl ⟨i,(hh k i).mpr hi⟩)]

def delivered (P : Plan m p) (k : Age p) (x : Row m p N) (a : Fin N → Bool) :=
  ∑ i, (changeAt P k (a i) (x i) : ℝ)

def coins (z : Fin N → Draw m p) := (∑ i, bit (z i).2) - (N:ℝ)/2

theorem high_total (x : Row m p N) :
    ∑ i, (readTest (x i):ℝ) = ((high x).card:ℝ) := by
  rw [high,← sum_boole];refine sum_congr rfl fun i _ => ?_
  unfold readTest;split <;> simp

theorem on_film (P : Plan m p) (π : Colony.Rule m p N) (x : Row m p N)
    (u : Film m p N) (s : ℕ) (i) :
    Follows P (transpose (Chance.shift s u) i)
      (fun j => π (s+j) (showAt P π x u (s+j)) i) (fun j => showAt P π x u (s+j) i) :=
  fun j _ => by dsimp only;rw [← add_assoc];rfl

end Background
end Competing
