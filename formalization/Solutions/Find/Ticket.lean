module
public import Solutions.Find.Tests

/-! The certificate names just a reset probability, finite table
of flips, pulse horizon and radius, and dyadic exponent. It does
not specify actions, values, a transition matrix or a covariance. -/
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

abbrev Ticket := ℚ × List ℚ × ℕ × ℚ × ℕ
variable {n p : ℕ}

def key (a : Pos n × Step n × Step n) := (a.1.val,a.2.1.val,a.2.2.val)
def table (n : ℕ) (l : List ℚ) : Trim n := fun i k j => lookup key l (i,k,j)

theorem table_complete (θ : Trim n) : ∃ l, table n l = θ := by
  have h : Function.Injective (@key n) := by
    rintro ⟨i,k,l⟩ ⟨j,k',l'⟩ hh
    simp [key] at hh
    exact Prod.ext (Fin.ext hh.1) (Prod.ext (Fin.ext hh.2.1) (Fin.ext hh.2.2))
  obtain ⟨l,hl⟩ := represent h (fun a => θ a.1 a.2.1 a.2.2)
  exact ⟨l,funext fun i => funext fun j => funext fun k => congrFun hl (i,j,k)⟩

theorem table_read {l : X → List ℚ} (h : PR u l) (n) :
    Reads (m := 2*n) (p := memory n) u (fun x => table n (l x)) :=
  fun _ _ _ => h.get (PR.const _) 0

theorem slow_test {e : X → ℚ} (h : PR u e) (p) :
    Test u (fun x => Memory.Table.Slow p (e x)) := by
  have hr := Reads.survive h
  exact (((PR.const 0).lt h).and (((PR.const 0).lt hr).and
    ((PR.const (99/100)).lt (hr.pow (p+2))))).congr fun _ =>
      ⟨fun g => ⟨g.1,g.2.1,g.2.2⟩,fun g => ⟨g.pos,g.survive,g.retain⟩⟩

theorem table_test {m : ℕ} {θ : X → Ctrl m → Birth.Tilt p} (h : Reads u θ)
    (S : Memory.Table m p) : Test u (fun x => S.perturb (θ x)) := by
  unfold Memory.Table.perturb
  apply Test.finite
  intro i
  refine (Test.fixed _).imp (Test.finite fun k => ((h i k k).eq (PR.const 0)).and ?_)
  unfold Birth.normRow
  exact (PR.fsum _ (fun l => (h i k l).qabs)).le (PR.const _)

def charge (b : ℚ) (s : ℕ) := b / (s+1:ℚ)

def Valid (w δ b : ℚ) (s : ℕ) (t : Ticket) :=
  let n := V.circuit.n
  let θ := table n t.2.1
  let a := sizeBall n t.1 δ
  let c := toVec (V.circuit.centerPt Logic.Table.lit w δ t.1 θ)
  t.1 < charge b s ∧ Memory.Table.Slow (memory n) t.1 ∧
    (V.circuit.layout.board w δ).table.perturb θ ∧ V.Calibrated w δ t.1 θ ∧
    V.circuit.pulseTest Logic.Table.lit w δ t.1 θ c a t.2.2.1 t.2.2.2.1 ∧
    s ≤ t.2.2.2.2 ∧ Inside n w δ t.1 t.2.2.2.1 t.2.2.2.2

def tune (w δ : ℚ) (t : Ticket) :=
  let n := V.circuit.n
  let θ := table n t.2.1
  let c := toVec (V.circuit.centerPt Logic.Table.lit w δ t.1 θ)
  setup w t.1 c (sizeBall n t.1 δ) t.2.2.2.1 t.2.2.2.2 (band w t.1 t.2.2.2.2)
    (V.covariance w δ t.1 θ v)

def result (w δ : ℚ) (t : Ticket) :=
  V.circuit.model Logic.Table.lit w δ t.1 (table V.circuit.n t.2.1) (tune V v w δ t)

theorem verify {s : X → ℕ} {t : X → Ticket} (hs : PR u s) (ht : PR u t) :
    Test u (fun x => Valid V w δ b (s x) (t x)) := by
  let n := V.circuit.n
  let θ := fun x => table n (t x).2.1
  let A := fun x => V.circuit.rig w δ (t x).1 (θ x)
  have hl := ht.snd.fst
  have he := ht.fst
  have hk := ht.snd.snd.fst
  have hr := ht.snd.snd.snd.fst
  have hj := ht.snd.snd.snd.snd
  have hh := table_read hl n
  have h : Readable u A := hh.device he (V.circuit.layout.board w δ).table
  have hc := V.circuit.center_pr Logic.Table.lit h
  have hp := (PR.const _).vr hc.coded
  exact (he.lt ((PR.const b).div (hs.rat.add (PR.const 1)))).and
    ((slow_test he _).and ((table_test hh _).and ((V.equation_test h).and
      ((Kick.guard_test (h.arm (V.circuit.values_pr Logic.Table.lit w δ he)) hp
        ((PR.const _).vr h.pi) (sizeBall_pr n δ he) hk hr _ _).and
          ((hs.nle hj).and (inside_test n w δ he hj hr))))))

end Find
end Calendar
end Competing
