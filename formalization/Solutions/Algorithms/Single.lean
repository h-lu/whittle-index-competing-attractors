module
public import Solutions.Algorithms.Complete
public import Solutions.Algorithms.Names
public import Solutions.Algorithms.SingleValue

/-! A single program on (arm code, charge name). -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology Finset
open scoped Classical
namespace Competing.Alg

theorem Test.trivial {X U : Type} [Primcodable U] {u : X → U} : Test u (fun _ => True) :=
  ((PR.const (u := u) 0).eq (PR.const (0:ℕ))).congr fun _ => by simp

structure Instance where
  d : ℕ
  A : RationalArm d
  good : A.good

structure Charged extends Instance where
  ν : ℚ

namespace Charged

def data (p : Charged) := (p.A.code,nameQ p.ν)

def mdp (p : Charged) : Problem (State p.d) Bool where
  row i a j := p.A.transition a i j
  reward i a := p.A.reward a i - p.ν * if a then 1 else 0
  allowed _ _ := True

theorem valid (p : Charged) : p.mdp.Valid := by
  refine ⟨⟨⟨0,p.good.1.1⟩⟩,fun _ => ⟨false,trivial⟩,fun i a j => ?_,
    fun i a => p.good.1.total a i⟩
  change 0 < (p.A.transition a i j : ℝ)
  exact_mod_cast p.good.2.1 a i j

theorem run : Runnable data (S := fun p => State p.d) (A := fun _ => Bool)
    (fun _ => Fin.val) (fun _ => id) mdp := by
  have ha : PR data (fun p => p.A.code) := (PR.input data).fst
  refine ⟨fun _ => Fin.val_injective,ha.dim.enumFin,enumBool data,?_,?_,?_⟩
  · intro Y V _ v r i a j hr hi hb hj
    exact (ha.sub r hr).transition hb hi hj
  · intro Y V _ v r i a hr hi hb
    have hν : PR v (fun y => (r y).ν) := PR.unname hr.snd
    have ht : PR v a := hb
    exact ((ha.sub r hr).reward ht hi).minus
      (hν.mul ((ht.eq (.const true)).ite (.const 1) (.const 0)))
  · intros; exact Test.trivial

theorem sound (p : Charged) {v : ℚ} {h : State p.d → ℚ} (hv : p.mdp.Cert v h) :
    ∃ f : Rule p.d, ∀ ι, p.A.real.singleOpt p.ν ι = v ∧
      Tendsto (p.A.real.singleAverage p.ν (fun _ i => PMF.pure (f i)) ι) atTop (𝓝 (v:ℝ)) := by
  obtain ⟨f,_,he,hu⟩ := hv.selector
  have hpay (a) (i) : (p.mdp.reward i a : ℝ) = p.A.real.r a i - p.ν * bit a := by
    cases a <;> simp [mdp,RationalArm.real,bit]
  refine ⟨f,Arm.single_optimum p.good.1 f _ (fun i => (h i : ℝ)) ?_ ?_⟩
  · intro i
    rw [he,hpay]
    rfl
  · intro i a
    have ht := hu i a trivial
    rw [hpay] at ht
    exact ht

end Charged

theorem charged_machine :
    ∃ c : Program, ∀ (d : ℕ) (A : RationalArm d), A.good → ∀ ν : ℚ,
      ∃ (v : ℚ) (f : Rule d), Prints c (A.code,nameQ ν) (nameQ v) ∧
        ∀ ι, A.real.singleOpt ν ι = v ∧
          Tendsto (A.real.singleAverage ν (fun _ i => PMF.pure (f i)) ι) atTop (𝓝 (v:ℝ)) := by
  obtain ⟨c,hc⟩ := Charged.run.machine fun p => p.valid.complete
  refine ⟨c,fun d A h ν => ?_⟩
  let p : Charged := ⟨⟨d,A,h⟩,ν⟩
  obtain ⟨v,_,hv,hprint⟩ := hc p
  obtain ⟨f,hf⟩ := p.sound hv
  exact ⟨v,f,hprint,hf⟩

end Competing.Alg
