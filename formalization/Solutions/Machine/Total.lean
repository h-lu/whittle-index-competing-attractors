module
public import Solutions.Machine.Repeat
public import Solutions.Queue.Simulation

/-! Uniform total programs without a prescribed time bound. Only
the fixed description and the finitely many possible instruction
keys need this interface. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Function
namespace Competing.Calendar.Machine

variable {I J : Type} {p : Scale I} {a b : I → ℕ}
variable {X Y Z W : Type} [Reg X] [Reg Y] [Reg Z] [Reg W]
variable {x : I → X} {y : I → Y} {z : I → Z}

def Total (f : X → Y) :=
  ∃ D : Device X Y, ∀ x, ∃ n, D.Result x n (f x)

theorem Simple.total {f : X → Y} (hf : Simple f) : Total f :=
  ⟨.pure hf,fun u => ⟨0,Device.instant hf u⟩⟩

namespace Total
variable {f : X → Y} {g : Y → Z}

theorem congr {f' : X → Y} (hf : Total f) (he : ∀ x, f x = f' x) : Total f' :=
  funext he ▸ hf

theorem comp (hg : Total g) (hf : Total f) : Total fun x => g (f x) := by
  obtain ⟨D,hD⟩ := hf
  obtain ⟨E,hE⟩ := hg
  refine ⟨D.serial E,fun x => ?_⟩
  obtain ⟨n,hn⟩ := hD x
  obtain ⟨m,hm⟩ := hE (f x)
  exact ⟨n+m,hn.serial hm⟩

theorem pair {g : X → Z} (hf : Total f) (hg : Total g) : Total fun x => (f x,g x) := by
  obtain ⟨D,hD⟩ := hf
  obtain ⟨E,hE⟩ := hg
  refine ⟨D.pair E,fun x => ?_⟩
  obtain ⟨n,hn⟩ := hD x
  obtain ⟨m,hm⟩ := hE x
  exact ⟨max n m,(hn.later (le_max_left ..)).pair (hm.later (le_max_right ..))⟩

theorem iterate {f : X → X} (hf : Total f) : Total (fun x : X × ℕ => f^[x.2] x.1) := by
  obtain ⟨D,hD⟩ := hf
  refine ⟨D.loop,fun ⟨u,n⟩ => ?_⟩
  choose b hb using hD
  let r := fun i => f^[i] u
  let t := (Finset.range n).sup (fun i => b (r i))
  refine ⟨n*(t+1),Device.runs (D := D) r ?_⟩
  intro i hi
  have h₁ : b (r i) ≤ t := Finset.le_sup (f := fun i => b (r i)) (Finset.mem_range.mpr hi)
  have h₂ : r (i+1) = f (r i) := iterate_succ_apply' ..
  rw [h₂]
  exact (hb _).later h₁

theorem repeatSteps (r : X → ℕ → Y) {n : X → ℕ} (hn : Total n)
    (h₀ : Total fun x => r x 0) {b : X × ℕ × Y → Y} (hb : Total b)
    (he : ∀ x i, r x (i+1) = b (x,i,r x i)) : Total fun x => r x (n x) := by
  let f := fun z : X × ℕ × Y => (z.1,z.2.1+1,b z)
  have hf : Total f := Simple.fst.total.pair (Simple.snd.left.inc.total.pair hb)
  have hi : Total (fun x : X => (x,0,r x 0)) :=
    Simple.id.total.pair ((Simple.nat _).total.pair h₀)
  refine (Simple.snd.right.total.comp (hf.iterate.comp (hi.pair hn))).congr fun x => ?_
  have hh (i) : f^[i] (x,0,r x 0) = (x,i,r x i) := by
    induction i with
    | zero => rfl
    | succ i ih => rw [iterate_succ_apply',ih,he]
  exact congrArg (fun z => z.2.2) (hh (n x))

end Total
end Competing.Calendar.Machine
