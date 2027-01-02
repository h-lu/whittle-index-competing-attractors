module
public import Solutions.Find.Ticket

/-! Assemble the whole construction name and compile the least
successful search. Larger inputs require smaller reset rates and
larger dyadic exponents, with unchanged circuit and physical layout. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace Competing
open Alg
variable {X U : Type} [Primcodable U] {u : X → U}
namespace Calendar
open Memory
namespace Find
variable {Y : Type} [Fintype Y] (V : Logic.Table Y) (v : Y → ℚ) {w δ ε κ b : ℚ}

theorem band_pr {e : X → ℚ} {k : X → ℕ} (w) (he : PR u e) (hk : PR u k) :
    PR u (fun x => (band w (e x) (k x)).code) := by
  have hd := distance_pr w he hk
  have hl (c : ℚ) := ((PR.const (1/2)).add (hd.mul (PR.const c))).qname
  exact (hl (3/5)).pair (hl (4/5))

theorem encode_model {m p : ℕ} {A : X → Hardware m p} {v : X → QVec (size m p)}
    {T : X → Tuning m p} (h : Readable u A) (hv : ∀ i, PR u (fun x => v x i))
    (hJ : PR u (fun x => (T x).J.code)) (hI : PR u (fun x => (T x).I.code))
    (hc : PR u (fun x => vecCode (T x).center))
    (ha : PR u (fun x => (T x).radius)) (he : PR u (fun x => (T x).triggerRadius))
    (hL : PR u (fun x => (T x).L)) (hl : PR u (fun x => (T x).land))
    (hs : ∀ i j, PR u (fun x => (T x).covariance i j)) :
    PR u (fun x => ((A x).pack (v x) (T x)).code) := by
  have hd := PR.fixedList fun i => PR.fixedVec (hs i)
  have ht := (PR.const (D₀ m p).val).pair ((PR.const (C₁ m p).val).pair
    ((PR.const (C₂ m p).val).pair ((PR.const (low m p).val).pair
      (hL.pair (hl.pair hd)))))
  exact ((h.arm hv).pair (hJ.pair (hI.pair (h.pi.pair
    (hc.pair (ha.qname.pair (he.qname.pair ht))))))).enc

theorem output {t : X → Ticket} (ht : PR u t) :
    PR u (fun x => (result V v w δ (t x)).code) := by
  let n := V.circuit.n
  let θ := fun x => table n (t x).2.1
  let A := fun x => V.circuit.rig w δ (t x).1 (θ x)
  have he := ht.fst
  have h : Readable u A := (table_read ht.snd.fst n).device he (V.circuit.layout.board w δ).table
  have hc := V.circuit.center_pr Logic.Table.lit h
  have hj := band_pr w he ht.snd.snd.snd.snd
  have hz : PR u (fun x => vecCode (tune V v w δ (t x)).center) := by
    simp only [tune,setup]
    exact hc.coded
  exact encode_model (T := fun x => tune V v w δ (t x)) h
    (V.circuit.values_pr Logic.Table.lit w δ he) hj hj hz (sizeBall_pr n δ he)
    ht.snd.snd.snd.fst (PR.const (period n)) (PR.const land) (V.covariance_pr h v)

theorem run (w δ b : ℚ) :
    ∃ c : Program, ∀ s : ℕ,
      (Halts c s ↔ ∃ t, Valid V w δ b s t) ∧
      (Halts c s → ∃ t, Valid V w δ b s t ∧ Prints c s (result V v w δ t).code) := by
  have h := PR.input (pairInput (W := Ticket) (id : ℕ → ℕ))
  exact Alg.search (u := id) (Valid V w δ b) (fun _ t => (result V v w δ t).code)
    (verify V h.fst h.snd) (output V v h.snd)

end Find
end Calendar
end Competing
