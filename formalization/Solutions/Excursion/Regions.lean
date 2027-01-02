module
public import Solutions.Excursion.Cheap
public import Solutions.Barrier.Entrances

/-! Region notation for the unmodified chain, and the entrance condition
on J. This is a geometric obligation on the eventual constructed arm. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Function Filter Topology Finset Real
open scoped Classical
namespace Competing
open Candidate
variable {d : ℕ} {C : Construction d} {b : Budget} {q r : ℝ} {x y : V d}

theorem simplex.cell_in (hx : simplex x) (S : Set ℝ) (hr : 0 < r) :
    ∀ᶠ b in budgets S, ∃ i : Cell d b, Cell.pt i ∈ ball x r := by
  filter_upwards [budgets.grid S d hr] with b hb
  obtain ⟨i,hi⟩ := hx.roundCell b
  exact ⟨i,i.simplex,by rw [tv_symm];exact hi.trans hb.le⟩

theorem cell_in {x : V d} (hx : simplex x) {b : Budget} {r : ℝ} (h : d/(b.N:ℝ) ≤ r) :
    ∃ i : Cell d b, Cell.pt i ∈ ball x r := by
  obtain ⟨i,hi⟩ := hx.roundCell b
  exact ⟨i,i.simplex,by rw [tv_symm];exact hi.trans h⟩

theorem near_ball {x : V d} {i : Cell d b} (h : Cell.near x r i) :
    Cell.pt i ∈ ball x r := ⟨i.simplex,le_of_lt h⟩

namespace Construction

def allEntrances (C : Construction d) :=
  ∀ q ∈ C.J.closed, ∀ E, C.D.orbit q E →
    C.D.between q E {C.π} = 0 ∨ C.D.between q E (C.H q) = 0

theorem allEntrances.restrict (ha : C.allEntrances) (hl : localStructure C) : C.entrances :=
  fun q hq => ha q (C.J.inside_closed (hl.2.1 hq))

def time (C : Construction d) := C.land*C.L
def base (C : Construction d) (i : Cell d b) := Cell.isIn C.A₀ i
def costly (C : Construction d) (i : Cell d b) := Cell.pt i ∈ C.A₁ b.alpha
def marker (C : Construction d) (i : Cell d b) := Cell.isIn C.trigger i
def gate (C : Construction d) (i : Cell d b) := C.base i ∨ C.marker i
def both (C : Construction d) (i : Cell d b) := C.base i ∨ C.costly i
def wait (C : Construction d) (hD : C.D.Stochastic) (i : Cell d b) :=
  (Arm.wChain hD b).duration C.base i

end Construction
namespace Candidate

theorem regions.radius (h : regions C) : 0 < (C.radius:ℝ) := Rat.cast_pos.mpr h.1

theorem regions.site (h : regions C) (hq : q ∈ C.J.closed) :
    C.D.orbit q (C.H q) := (h.2.2.2.1 _ hq).2.2.1.1

theorem regions.time (h : regions C) (hq : q ∈ C.J.closed) : 0 < C.time :=
  Nat.mul_pos h.2.1 (h.2.2.2.1 _ hq).1.2.1

theorem regions.land (h : regions C) (hq : q ∈ C.J.closed) (hx : x ∈ C.A₀) :
    (C.D.fluid q)^[C.time] x = C.π := ((h.2.2.2.1 _ hq).2.2.2.2.2.1 _ hx).2.2.1

theorem regions.lands (h : regions C) (hq : q ∈ C.J.closed) (hy : y ∈ C.H q)
    (hx : x ∈ ball y C.radius) : (C.D.fluid q)^[C.time] x = y :=
  (h.2.2.2.1 _ hq).2.2.2.2.2.2 _ hy _ hx

theorem regions.stay (h : regions C) (hq : q ∈ C.J.closed) (hx : x ∈ C.A₀) (n : ℕ) :
    (C.D.fluid q)^[n] x ∈ C.A₀ := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [iterate_succ_apply']
    exact ((h.2.2.2.1 _ hq).2.2.2.2.2.1 _ ih).1

theorem regions.separate (h : regions C) (hq : q ∈ C.J.closed) (hx : x ∈ C.A₀)
    (hy : y ∈ C.H q) : C.radius < tv x y := by
  by_contra! hn
  exact Set.disjoint_left.mp ((h.2.2.2.1 _ hq).2.2.2.1 _ hy) hx ⟨hx.1,hn⟩

theorem regions.disjoint (h : regions C) (hq : q ∈ C.J.closed) (hx : x ∈ C.A₁ q) :
    x ∉ C.A₀ := by
  obtain ⟨y,hy,hh⟩ := hx
  exact fun he => (h.separate hq he hy).not_ge hh.2

theorem pulse.inside (h : pulse C) (hq : q ∈ C.J.closed) :
    C.trigger ⊆ C.A₁ q :=
  let ⟨_,_,_,_,_,_,hv⟩ := h
  (hv _ hq).1

theorem transfer.fixed (ht : transfer C) (hq : q ∈ C.J.closed) :
    C.D.Fixed q C.π := ((ht.2.1.1 _ hq).2.2.1 _).mpr rfl

end Candidate

theorem Construction.allEntrances.gates (ha : C.allEntrances)
    (ht : transfer C) (hr : regions C) (hp : pulse C) :
    C.D.access C.J.closed (C.A₀ ∪ C.trigger) := by
  intro q hq x hx
  have hg := ht.1.1
  have hf := (ht.2.1.1 _ hq).2.2.2.2.2.1
  obtain ⟨E,hE,he⟩ := (hf.min_zero hg.1 hg.pos hx).1
  rcases ha q hq E hE with h|h
  · exact ⟨_,hr.2.2.1,Arm.free_after hg.1 hg.pos hx hE (ht.fixed hq).orbit
      (mem_singleton_self _) he h,_,hr.radius,Set.subset_union_left⟩
  obtain ⟨_,_,_,η,_,hη,hv⟩ := hp
  obtain ⟨y,hy,hh⟩ := (hv q hq).2.1
  have ho := hr.site hq
  refine ⟨_,ho.simplex hg.1 hy,Arm.free_after hg.1 hg.pos hx hE ho hy he h,η,hη,?_⟩
  intro z hz
  exact Or.inr ⟨hz.1,(tv_triangle _ y _).trans (by linarith [hz.2])⟩

theorem Construction.allEntrances.durations (ha : C.allEntrances)
    (ht : transfer C) (hr : regions C) (hp : pulse C) {e : ℝ} (he : 0 < e) :
    ∀ᶠ b in budgets C.J.closed, (Arm.wChain ht.1.1.1 b).absorbing C.gate ∧
      ∀ x : Cell d b, (Arm.wChain ht.1.1.1 b).duration C.gate x ≤ b.decay (-e) :=
  (ha.gates ht hr hp).duration ht.1.1.1 ht.1.1.pos isCompact_Icc he

end Competing
