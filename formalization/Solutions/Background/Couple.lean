module
public import Solutions.Background.Trace

/-! A deterministic terminal comparison for arbitrary histories on a
memory window. The two initial nodes need not agree. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing

open Memory Memory.Node Colony
namespace Background
variable {m p N K t u : ℕ} {P : Plan m p}

variable {x y : ℕ → Node m p} {z w : Data m p} {a b : ℕ → Bool}

def Follows (P : Plan m p) (z : Data m p) (a : ℕ → Bool) (x : ℕ → Node m p) :=
  ∀ j, j < p+2 → x (j+1) = tick P (z j) (a j) (x j)

structure Together (z w : Data m p) : Prop where
  back : ∀ j, j < p+2 → (z j).1 = (w j).1
  last : (z (p+1)).2 = (w (p+1)).2

theorem Together.swap (h : Together z w) : Together w z :=
  ⟨fun j hj => (h.back j hj).symm,h.last.symm⟩

theorem Together.control (h : Together z w)
    (hx : Follows P z a x) (hy : Follows P w b y)
    (j) (hj : 0 < j) (hu : j ≤ p+2) (i) : x j = ctrl i ↔ y j = ctrl i := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  rw [hx _ hu,hy _ hu,destination,destination,h.back _ hu]

theorem earlier (k : Age p) : 0 < time k ∧ time k ≤ p+1 := by
  unfold time;have := k.isLt;omega

theorem Together.final (h : Together z w)
    (hx : Follows P z a x) (hy : Follows P w b y)
    (ha : ∀ k : Age p, ∀ i, x (time k) = ctrl i →
      issue P (z (time k)) i (b (time k)) k = true →
      issue P (z (time k)) i (a (time k)) k = true) :
    above (y (p+2)) = true → above (x (p+2)) = true := by
  let c := (z (p+1)).2
  suffices ∀ j l : ℕ, j + l = p+1 →
      report c (y (j+1)) l = true → report c (x (j+1)) l = true from this (p+1) 0 rfl
  intro j
  induction j with
  | zero =>
    intro l he
    rw [show l = p+1 by omega,expire,expire]
    exact id
  | succ j ih =>
    intro l he
    have hl : j+1 < p+2 := by omega
    have hc : l = 0 → (z (j+1)).2 = c := fun h' => by rw [show j+1 = p+1 by omega]
    have hw : l = 0 → (w (j+1)).2 = c :=
      fun h' => by rw [show j+1 = p+1 by omega,← h.last]
    rw [hx _ hl,hy _ hl,tick,tick,h.back _ hl]
    cases (w (j+1)).1.dest
    · simp only [Option.getD]
      have hs : x (j+1) = spare ↔ y (j+1) = spare := by
        rw [hx _ (by omega),hy _ (by omega),extra,extra,h.back _ (by omega)]
      by_cases hh : x (j+1) = spare
      · rw [hh,hs.mp hh,fresh,fresh,h.back _ hl]
        exact id
      by_cases hg : ∃ i, x (j+1) = ctrl i
      · obtain ⟨i,hi⟩ := hg
        have hv := (h.control hx hy _ (by omega) hl.le _).mp hi
        let k : Age p := ⟨l,by omega⟩
        have ht : time k = j+1 := by unfold time;dsimp only [k];omega
        have hp := ha k i (by rw [ht];exact hi)
        rw [ht] at hp
        rw [hi,hv,born P _ c i _ k,born P _ c i _ k]
        have he : issue P (w (j+1)) i (b (j+1)) = issue P (z (j+1)) i (b (j+1)) := by
          simp only [issue,h.back _ hl]
        rw [he]
        exact hp
      have hx' : old (x (j+1)) := ⟨hh,fun i hi => hg ⟨i,hi⟩⟩
      have hy' : old (y (j+1)) :=
        ⟨mt hs.mpr hh,fun i => mt (h.control hx hy _ (by omega) hl.le i).mpr (hx'.2 i)⟩
      rw [carry _ _ hy' _ _ hw,carry _ _ hx' _ _ hc]
      exact ih _ (by omega)
    exact id

end Background
end Competing
