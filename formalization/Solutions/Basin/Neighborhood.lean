module
public import Solutions.Basin.Continuity

/-! Equality of two finite iterates is locally forced at every
locked state. A compact graph turns these local conclusions into a
positive radius in total variation. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology Competing.Memory
namespace Competing.Calendar

theorem uniform_radius {d : ℕ} {S : Set ℝ} (hs : IsCompact S)
    {f : ℝ → V d} (hf : Continuous f) {P : ℝ → V d → Prop}
    (hp : ∀ q ∈ S, ∀ᶠ a : ℝ × V d in 𝓝 (q,f q), P a.1 a.2) :
    ∀ᶠ e : ℝ in 𝓝 0, ∀ q ∈ S, ∀ x, tv x (f q) ≤ e → P q x := by
  have hh := hs.image (continuous_id.prodMk hf)
  let U := {a : ℝ × V d | P a.1 a.2}
  obtain ⟨r,hr,ht⟩ := hh.exists_thickening_subset_open (isOpen_interior (s := U))
    (Set.image_subset_iff.mpr fun q hq => mem_interior_iff_mem_nhds.mpr (hp q hq))
  filter_upwards [eventually_lt_nhds (_root_.half_pos hr)] with e he
  intro q hq x hx
  refine interior_subset (s := U) (a := (q,x)) (ht (Metric.mem_thickening_iff.mpr
    ⟨(q,f q),⟨q,hq,rfl⟩,?_⟩))
  rw [Prod.dist_eq,dist_self,dist_eq_norm]
  exact max_lt hr ((tv_norm _ _).trans_lt (by linarith))

theorem near_all {Y : Type*} {l : Filter Y} {p : ℕ → Y → Prop} {k : ℕ}
    (h : ∀ i < k, ∀ᶠ a in l, p i a) : ∀ᶠ a in l, ∀ i < k, p i a :=
  (Set.finite_Iio k).eventually_all.mpr h

namespace Circuit
variable {X : Type} [Fintype X] {C : Circuit X} {on : X → Bool} {w δ ε : ℚ}
  {θ : Trim C.n} {q : ℝ} {k : ℕ}
namespace Setting
variable (h : C.Setting on) (hp : C.layout.Room w δ)
    (hb : (C.layout.board w δ).Built ε θ)
include h hp hb

theorem read_trace (hq : inBand δ ε q) (v : Values C.n) (r t) :
    measureAt (C.layout.board w δ) ε θ v q (C.trace on w δ ε θ q r) t =
      C.schedule on w δ ((C.rig w δ ε θ).β q) (r+t) := by
  have hc := h.cycle hp hb hq
  rw [measureAt,trace,hc.iterate,hc.measured]
  rfl

theorem aligned (hq : inBand δ ε q) (v : Values C.n) (r k) :
    ∀ᶠ a : ℝ × Space C.n in 𝓝 (q,C.trace on w δ ε θ q r), ∀ t < k,
      C.Aligned on w δ ((C.rig w δ ε θ).β q) (r+t)
        (measureAt (C.layout.board w δ) ε θ v a.1 a.2 t) := by
  refine near_all fun t _ => ?_
  have hs := h.robust hp (hb.parameter hq) (r+t)
  have he := h.read_trace hp hb hq v r t
  change _ = C.schedule on w δ ((C.layout.board w δ).apparatus ε θ |>.β q) (r+t) at he
  have ht := ((C.layout.board w δ).continuous_mean ε θ v t).tendsto (q,C.trace on w δ ε θ q r)
  dsimp only at ht
  rw [he] at ht
  exact ht.eventually hs

theorem nearby (hq : inBand δ ε q) (v : Values C.n) (r) (hk : memory C.n+3+span C.n ≤ k) :
    ∀ᶠ a : ℝ × Space C.n in 𝓝 (q,C.trace on w δ ε θ q r),
      inBand δ ε a.1 → simplex a.2 →
      let f := ((C.rig w δ ε θ).arm v).real.fluid a.1
      f^[k] a.2 = f^[k] (C.trace on w δ ε θ a.1 r) := by
  let g (a : ℝ × Space C.n) := (a.1,C.trace on w δ ε θ a.1 r)
  have hg : Continuous g :=
    continuous_fst.prodMk ((C.trace_cont on w δ ε θ r).comp' continuous_fst)
  have hs := h.aligned hp hb hq v r k
  have ht : Tendsto g (𝓝 (q,C.trace on w δ ε θ q r)) (𝓝 (q,C.trace on w δ ε θ q r)) :=
    hg.tendsto _
  filter_upwards [hs,ht.eventually hs] with a ha he hq' hx
  have hu : simplex (C.trace on w δ ε θ a.1 r) := (h.cycle hp hb hq').simplex r
  dsimp only [g] at he
  exact h.valid.matching (q := a.1) (v := v) hb hx hu hk ha he

theorem uniform (v : Values C.n) (hk : memory C.n+3+span C.n ≤ k) :
    ∀ᶠ e : ℝ in 𝓝 0, ∀ r < period C.n, ∀ q, inBand δ ε q →
      ∀ x ∈ ball (C.trace on w δ ε θ q r) e,
      (((C.rig w δ ε θ).arm v).real.fluid q)^[k] x = C.trace on w δ ε θ q (r+k) := by
  refine near_all fun r _ => ?_
  have hs : IsCompact {q | inBand δ ε q} := isCompact_Icc
  have hu := uniform_radius hs (C.trace_cont on w δ ε θ r)
    (P := fun q x => inBand δ ε q → simplex x →
      let f := ((C.rig w δ ε θ).arm v).real.fluid q
      f^[k] x = f^[k] (C.trace on w δ ε θ q r))
    (fun _ hq => h.nearby hp hb hq v r hk)
  filter_upwards [hu] with e he
  intro q hq x hx
  exact (he q hq x hx.2 hq hx.1).trans ((h.cycle hp hb hq).iterate v r k)

end Setting
end Circuit
end Competing.Calendar
