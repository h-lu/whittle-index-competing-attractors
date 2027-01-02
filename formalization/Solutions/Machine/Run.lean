module
public import Solutions.Machine.Act

/-! Uniform finite interpreter. Each fixed description eventually
fits the time allowance, even though there is no common bound on
the descriptions. The tape is reinitialized on every invocation. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Function
namespace Competing.Calendar.Machine

variable {I J : Type} {p : Scale I} {a b : I → ℕ}
variable {X Y Z W : Type} [Reg X] [Reg Y] [Reg Z] [Reg W]
variable {x : I → X} {y : I → Y} {z : I → Z}
open Competing.Tape (Bits)

structure Ready (e t : ℕ) : Prop where
  load : loader.Result e t (Tape.start e)
  find : ∀ s ∈ states e, ∀ a < 4, reader.Result (e,s,a) t (command (e,s,a))

theorem ready_late (e) : ∃ n, ∀ t ≥ n, Ready e t := by
  obtain ⟨k,hk⟩ := finite_time e
  obtain ⟨m,hm⟩ := load_time e
  exact ⟨max k m,fun t ht => ⟨hm.later (by omega),fun s hs a ha => hk s hs a ha t (by omega)⟩⟩

theorem Ready.instruction {e t} (h : Ready e t) (i) :
    let z := request e (execute e i)
    reader.Result z t (command z) := by
  dsimp only [request]
  rw [scan_read (proper e i).right.head]
  exact h.find _ (proper e i).state _ (proper e i).right.head

namespace Fast

theorem apply_device (D : Device Y Z) (hy : Fast p x y)
    (h : ∀ i, D.Result (y i) (p i) (z i)) : Fast p x z :=
  hy.thenRun ⟨D,1,fun i => by rw [pow_one];exact h i⟩

theorem simulate {e : I → ℕ} (he : Fast p x e) (ha : Fast p x a) (hs : Small p a)
    (hr : ∀ i, Ready (e i) (p i)) :
    Fast p x (fun i => execute (e i) (a i)) := by
  let r := fun i => execute (e i)
  have h₀ : Fast p x (fun i => r i 0) := apply_device loader he (fun i => (hr i).load)
  refine repeatSteps r ha hs h₀ ?_
  have hv : Fast (p.during a) (entry x r) (fun u => r u.arg u.k) := previous
  have hc := (he.outer.pair hv).map request_simple
  have hm : Fast (p.during a) (entry x r) (fun u => command (request (e u.arg) (r u.arg u.k))) :=
    apply_device reader hc (fun u => (hr u.arg).instruction u.k)
  exact ((hv.pair hm).map act_simple).congr (fun u => act_step (proper _ _))

theorem len {w : I → Bits} (h : Fast p x w) : Fast p x (fun i => (w i).length) :=
  h.map Simple.id.len

theorem nil : Fast p x (fun _ => ([] : Bits)) := Simple.nil.fast p x

theorem push {w : I → Bits} {b : I → Bool} (hb : Fast p x b) (hw : Fast p x w) :
    Fast p x (fun i => b i :: w i) := (hb.pair hw).map (Simple.fst.push Simple.snd)

theorem top {w : I → Bits} (h : Fast p x w) : Fast p x (fun i => (w i).headD false) :=
  h.map Simple.id.top

theorem tail {w : I → Bits} (h : Fast p x w) : Fast p x (fun i => (w i).tail) :=
  h.map Simple.id.drop

theorem takePair {w : I → Bits} (hw : Fast p x w) (ha : Fast p x a) (hs : Small p a) :
    Fast p x (fun i => (((w i).take (a i)).reverse,(w i).drop (a i))) := by
  let r := fun i (k : ℕ) => (((w i).take k).reverse,(w i).drop k)
  refine repeatSteps r ha hs (by simpa [r] using (nil.pair hw)) ?_
  have h : Fast (p.during a) (entry x r) (fun u => r u.arg u.k) := previous
  refine ((h.right.len.pos.branch (h.right.top.push h.left) h.left).pair h.right.tail).congr ?_
  intro u
  simp only [r,List.take_add_one,List.reverse_append,List.tail_drop]
  rw [← List.head?_drop]
  have he (l s : Bits) : (if decide (0 < l.length) then l.headD false :: s else s) =
      l.head?.toList.reverse ++ s := by cases l <;> simp
  exact congrArg (fun a => (a,(w u.arg).drop (u.k+1)))
    (he ((w u.arg).drop u.k) ((w u.arg).take u.k).reverse)

theorem reverse {w : I → Bits} (hw : Fast p x w) (hs : Small p (fun i => (w i).length)) :
    Fast p x (fun i => (w i).reverse) := by
  simpa using (hw.takePair hw.len hs).left

theorem output {e : I → ℕ} (he : Fast p x e) (ha : Fast p x a) (hs : Small p a)
    (hr : ∀ i, Ready (e i) (p i)) :
    Fast p x (fun i => (execute (e i) (a i)).output) := by
  have h : Fast p x (fun i => (execute (e i) (a i)).output.reverse) :=
    ((he.simulate ha hs hr).map Simple.fields).right.right.right
  simpa using h.reverse (hs.mono fun i => by rw [List.length_reverse];exact (proper _ _).length)

end Fast
end Competing.Calendar.Machine
