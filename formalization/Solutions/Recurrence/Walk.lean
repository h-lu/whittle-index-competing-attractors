module
public import Solutions.Recurrence.Metric

/-! Nonempty walks. Mapping a circular walk only needs the edge
condition on vertices of circular walks, even for a discontinuous map. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Relation Filter Topology
open scoped Classical
namespace Competing

theorem map_circular {X Y : Type*} {r : X → X → Prop} {s : Y → Y → Prop}
    (f : X → Y) (hf : ∀ a b, r a b → TransGen r a a → TransGen r b b → s (f a) (f b))
    {x : X} (hx : TransGen r x x) : TransGen s (f x) (f x) := by
  suffices ∀ y, TransGen r x y → TransGen r y x → TransGen s (f x) (f y) from
    this x hx hx
  intro y hy
  induction hy with
  | single ha =>
    intro hr
    exact .single (hf _ _ ha hx (hr.tail ha))
  | tail hb hc ih =>
    intro hr
    exact (ih (TransGen.head hc hr)).tail (hf _ _ hc ((TransGen.head hc hr).trans hb) (hr.trans (hb.tail hc)))

namespace Arm
variable {d : ℕ} {D : Arm d} {q ε δ : ℝ} {x y : V d}

def jump (D : Arm d) (q ε : ℝ) (x y : V d) : Prop :=
  simplex x ∧ simplex y ∧ tv y (D.fluid q x) ≤ ε

abbrev circle (D : Arm d) (q ε : ℝ) (x : V d) := TransGen (D.jump q ε) x x

theorem circle.valid (h : D.circle q ε x) : Competing.simplex x := by
  cases h with
  | single e => exact e.1
  | tail _ e => exact e.2.1

theorem circle.prev (h : D.circle q ε x) : ∃ y, D.circle q ε y ∧ D.jump q ε y x := by
  cases h with
  | single e => exact ⟨x,.single e,e⟩
  | tail g e => exact ⟨_,.head e g,e⟩

theorem circle.mono (h : D.circle q ε x) (he : ε ≤ δ) : D.circle q δ x :=
  map_circular (s := D.jump q δ) id (fun _ _ e _ _ => ⟨e.1,e.2.1,e.2.2.trans he⟩) h

theorem circle.move (hD : D.Stochastic) (h : D.circle q ε x) (hy : simplex y) :
    D.circle q (ε + (flowL d + 1 : ℝ)*tv y x) y := by
  let f := fun z => if z = x then y else z
  have hf (a : V d) (ha : simplex a) : simplex (f a) ∧ tv (f a) a ≤ tv y x := by
    by_cases he : a = x
    · subst a; simp [f,hy]
    · simp [f,he,ha,tv_nonneg]
  have e : f x = y := by simp [f]
  suffices D.circle q (ε + (flowL d + 1 : ℝ)*tv y x) (f x) by rwa [e] at this
  apply map_circular f _ h
  intro a b hab _ _
  obtain ⟨ha,hta⟩ := hf a hab.1
  obtain ⟨hb,htb⟩ := hf b hab.2.1
  refine ⟨ha,hb,?_⟩
  have h1 := (flow_lip hD q (f a) a).trans
    (mul_le_mul_of_nonneg_left hta (flowL_pos d).le)
  rw [tv_symm (D.fluid q (f a))] at h1
  linarith [tv_triangle (f b) b (D.fluid q (f a)),tv_triangle b (D.fluid q a)
    (D.fluid q (f a)),hab.2.2]

theorem walk_path (h : TransGen (D.jump q ε) x y) :
    ∃ n : ℕ, ∃ p : ℕ → V d, 0 < n ∧ p 0 = x ∧ p n = y ∧
      ∀ k < n, D.jump q ε (p k) (p (k+1)) := by
  induction h with
  | @single b e =>
    refine ⟨1,fun i => if i = 0 then x else b,one_pos,rfl,by simp,?_⟩
    intro k hk
    have : k = 0 := by omega
    simpa [this] using e
  | @tail b c _ e ih =>
    obtain ⟨n,p,hn,h0,hb,hp⟩ := ih
    refine ⟨n+1,fun i => if i ≤ n then p i else c,by omega,by simp [h0],by simp,?_⟩
    intro k hk
    by_cases hkn : k < n
    · simpa [hkn.le,Nat.succ_le_of_lt hkn] using hp k hkn
    · have : k = n := by omega
      simpa [this,hb] using e

theorem path_walk (p : ℕ → V d) {n : ℕ} (hn : 0 < n)
    (hp : ∀ k < n, D.jump q ε (p k) (p (k+1))) :
    TransGen (D.jump q ε) (p 0) (p n) := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => exact .single (hp _ (by omega))
    | succ m => exact (ih (by omega) (fun k hk => hp k (by omega))).tail (hp _ (by omega))

theorem chain_iff_circle :
    D.chain q x ↔ ∀ ε : ℝ, 0 < ε → D.circle q ε x := by
  constructor
  · rintro ⟨hx,h⟩ ε he
    obtain ⟨n,p,hn,h0,hn',hp⟩ := h ε he
    have hh : TransGen (D.jump q ε) (p 0) (p n) := by
      apply path_walk p hn
      intro k hk
      refine ⟨(hp k hk).1,?_,(hp k hk).2⟩
      by_cases hkn : k+1 = n
      · rwa [hkn,hn']
      · exact (hp _ (by omega)).1
    rwa [h0,hn'] at hh
  · intro h
    refine ⟨(h 1 one_pos).valid,fun ε he => ?_⟩
    obtain ⟨n,p,hn,h0,h1,hp⟩ := walk_path (h ε he)
    exact ⟨n,p,hn,h0,h1,fun k hk => ⟨(hp k hk).1,(hp k hk).2.2⟩⟩

end Arm
end Competing
