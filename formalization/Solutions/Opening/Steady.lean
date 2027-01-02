module
public import Solutions.Opening.Cold

/-! Preservation of the old positive lock until the opposite ascent. The older opposite reading comes from the actual half-period lag. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing.Calendar
namespace Logic.Table
open Gate
variable {Y : Type} [Fintype Y] {U : Table Y}
local notation "nn" => U.circuit.n
variable {i : Fin U.circuit.n} {g : Gate Y} {x y : Fin U.circuit.n → ℝ}

variable {v z : ℕ → ℝ} {w δ : ℚ} {β κ : ℝ} {a b s t u m j : ℕ}
local notation "B₁" => U.circuit.layout.board w δ
local notation "X₁" => takeAt (Board.gates B₁ z) t i.succ false
local notation "X₂" => takeAt (Board.gates B₁ z) t i.succ true
local notation "O" => rows (Board.gates B₁ z)

variable {d l r : ℕ}
local notation "L" => period nn
local notation "H" => half nn
local notation "S" => span nn
namespace Frame
variable (f : U.Frame w δ β κ v z a b j)
include f

omit f in
theorem hot (hs : S ≤ s)
    (hv : ∀ u, s ≤ u+S → u < s+H → u ≡ s [MOD L] → 1/5 ≤ v u) (i : Fin nn) :
    heat i v (s+slot i.succ) = 1 := by
  apply heat_full
  intro k hk
  have hh := back_bounds (s+slot i.succ) k (by omega)
  have hl := slot_lt i.succ
  exact hv _ (by omega) (by omega) (from_slot hs hk)

theorem steady_step (hs : readyAt nn j a ≤ s) (he : marked nn b v s)
    (ht : s+H ≤ b) (hp : U.Steady w δ z (s-L)) (hc : U.Cold w δ z (s-L-H))
    (hv : ∀ u, s ≤ u+S → u < s+H → u ≡ s [MOD L] → 1/5 ≤ v u) :
    U.Steady w δ z s := by
  have hmm : L+H ≤ S := by unfold span period;omega
  have ha : a+S ≤ s := by unfold readyAt at hs;omega
  have h₁ (i : Fin nn) : takeAt ((B₁).gates z) (s+slot i.succ) i.succ false = O (s-L) := by
    have hm := row_base (g := (B₁).gates z) i.succ (s-L)
    rwa [Nat.sub_add_cancel (show L ≤ s by omega)] at hm
  have h₂ (i : Fin nn) : takeAt ((B₁).gates z) (s+slot i.succ) i.succ true = O (s-L-H) := by
    have hh : lift nn true = H := rfl
    have hm := row_take (g := (B₁).gates z) true i.succ (t := s-L) (by omega)
    rwa [Nat.sub_add_cancel (show L ≤ s by omega),hh] at hm
  constructor
  · intro i hi
    have hu := slot_lt i.succ
    have hh := f.routed (i := i) hs he (by omega)
    exact f.win.upper_guard (by omega) (by omega) hh.1 hh.2 hi (by rw [h₁];exact hp.holds)
      (hot (U := U) (by omega) hv i)
  intro i hi
  have hu := slot_lt i.succ
  have hh := f.routed (i := i) hs he (by omega)
  exact f.win.lower_guard (by omega) (by omega) hh.1 hh.2 hi (by rw [h₁];exact hp.holds)
    (by rw [h₂];exact hc.rest)

theorem steady (ha : readyAt nn j a + 2*S ≤ l) (hr : r ≡ d+H [MOD L])
    (hp : ∀ s, l ≤ s+2*S → s+H ≤ l → s ≡ d [MOD L] → U.Steady w δ z s)
    (hc : ∀ s, l ≤ s+2*S → s+H ≤ l → s ≡ r [MOD L] → U.Cold w δ z s)
    (hv : ∀ u, l ≤ u+2*S → u < t → u ≡ d [MOD L] → 1/5 ≤ v u)
    (hw : ∀ u, l ≤ u+2*S → u < t → u ≡ r [MOD L] → v u ≤ 7/10)
    (hb : t ≤ b) (hs : l ≤ s+2*S) (ht : s+H ≤ t)
    (hd : s ≡ d [MOD L]) : U.Steady w δ z s := by
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    rcases le_or_gt (s+H) l with hl|hl
    · exact hp s hs hl hd
    have hh := length_pos nn
    have hm : L+2*H ≤ S := by unfold span period;omega
    have hs' : s-L ≡ s [MOD L] :=
      (Nat.modEq_iff_dvd' (by omega)).mpr (by rw [show s-(s-L) = L by omega])
    have hp' := half_pos nn
    have hh' : 2*H = L := rfl
    have he : s-L-H ≡ s+H [MOD L] :=
      (Nat.modEq_iff_dvd' (by omega)).mpr (by rw [show s+H-(s-L-H) = 2*L by omega];exact dvd_mul_left ..)
    have hx : 2/100 ≤ v s := by linarith [hv s hs (by omega) hd]
    have hd' : s-L-H ≡ r [MOD L] := he.trans ((hd.add_right _).trans hr.symm)
    have hy : s-L-H ≡ s [MOD H] :=
      (shrink he).trans (by simp [Nat.ModEq])
    exact f.steady_step (by omega) ⟨s,by omega,by omega,by omega,hx,Nat.ModEq.rfl⟩
      (by omega) (ih _ (by omega) (by omega) (by omega) (hs'.trans hd))
      (f.cold ha hc hw hb (by omega) (by omega) hd'
        ⟨s,by omega,by omega,by omega,hx,hy⟩)
      (fun _ h₁ h₂ he' => hv _ (by omega) (by omega) (he'.trans hd))

end Frame

end Logic.Table
end Competing.Calendar
