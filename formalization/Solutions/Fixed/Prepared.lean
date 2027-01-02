module
public import Solutions.Find.Complete
public import Solutions.Escape.Entrances
public import Solutions.Profile.Law
public import Solutions.Capacity.Separation
public import Solutions.Spectrum.Consequences

/-! Separate the deterministic output of the construction from
the stochastic selection and quantitative barrier estimates. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace Competing
open Memory

open Candidate
variable {d : ℕ} {C : Construction d}

namespace Calendar

structure Prepared (C : Construction d) : Prop where
  data : transferData C
  dynamics : transferDynamics C
  comparison : ∃ c, permanentComparison C C.J.closed C.Vstar c
  prices : Candidate.prices C
  regions : Candidate.regions C
  pulse : Candidate.pulse C
  entrances : C.allEntrances

namespace Prepared
variable (h : Prepared C)
include h

theorem profile : profileLaw C := h.data.profile

theorem inner :
    ∃ I, Prepared {C with I := I} ∧ localStructure {C with I := I} := by
  obtain ⟨c,hc⟩ := Atlas.machine
  obtain ⟨t,ht,hp⟩ := hc C h.data.1 h.data.2.2.1 fun _ hq => (h.dynamics.1 _ hq).2.2.2.2.2.1
  refine ⟨Atlas.segment t,⟨?_,h.dynamics,h.comparison,h.prices,h.regions,h.pulse,h.entrances⟩,
    Atlas.sound h.data.1 h.data.2.2.1 t ht hp⟩
  obtain ⟨ha,hb,hj,hl,hs,hm,he,p,hp'⟩ := h.data
  exact ⟨ha,hb,hj,hl,hs,hm,he,Atlas.update (C := C) (I := Atlas.segment t)
    (l := Atlas.rowCode d t.1) hp' hp⟩

theorem transfer_of (hf : transferFormula C) (hl : logBounds C C.J.closed) : transfer C :=
  ⟨h.data,h.dynamics,h.comparison,hf,hl⟩

end Prepared

namespace Find
open Logic.Table
variable {Y : Type} [Fintype Y] {V : Logic.Table Y} {v : Y → ℚ} {t : Ticket}
    {w δ κ b : ℚ}

theorem data (hg : V.Gains) (hv : Logic.Quiet V.P v)
    (hw : Kick.Tuned V.circuit.layout w κ δ) (ht : Valid V w δ b 0 t)
    (hp : ∃ c : Program, Prints c (0:ℕ) (result V v w δ t).code) :
    transferData (result V v w δ t) := by
  have hh := control V v hg hw ht
  obtain ⟨h₁,h₂,_⟩ := hh.family.realized
  let C := result V v w δ t
  have hj : C.J.nontrivial := hh.interval
  have hs : C.sigma.PosDef := definite hv hw.room hh.built ht.2.2.2.1
  exact ⟨h₁,h₂,hj,length_pos _,hs,(C.scale_strict hj).strictMonoOn _,
    C.bijective hj,hp⟩

theorem prepared (hg : V.Gains) (hv : Logic.Quiet V.P v) (hd : V.P.Decays)
    (hw : Kick.Tuned V.circuit.layout w κ δ) (ht : Valid V w δ b 0 t)
    (hp : ∃ c : Program, Prints c (0:ℕ) (result V v w δ t).code) :
    Prepared (result V v w δ t) := by
  have hh := control V v hg hw ht
  exact ⟨data hg hv hw ht hp,dynamics hg hd hw hh.toConfig,hh.comparison hw.toOrder,
    hh.prices,hh.regions,hh.pulse_law,entrances hg hd hw hh.toConfig⟩

theorem select (hg : V.Gains) (hv : Logic.Quiet V.P v) (hd : V.P.Decays)
    (hw : Kick.Tuned V.circuit.layout w κ δ) (hb : 0 < b) :
    ∃ t I, Valid V w δ b 0 t ∧
      let C := {result V v w δ t with I := I}
      Prepared C ∧ localStructure C := by
  obtain ⟨c,hc⟩ := producer V v hg hw hb
  obtain ⟨t,ht,hp⟩ := hc 0
  obtain ⟨I,hi⟩ := (prepared hg hv hd hw ht ⟨c,hp⟩).inner
  exact ⟨t,I,ht,hi⟩

end Find
end Calendar
end Competing
