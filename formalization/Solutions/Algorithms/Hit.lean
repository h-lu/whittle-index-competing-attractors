module
public import Solutions.Algorithms.Log
public import Solutions.Algorithms.Population

/-! A finite-horizon calculation by rational backward recursion on labelled
states. The check does not depend on a canonical choice within tied states. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace Competing.Alg
variable {d : ℕ} {b : Budget} {A : RationalArm d} {n : ℕ} {l : List ℚ} {y : Pop d b}

def hitVal (l : List ℚ) (t : ℕ) (x : Pop d b) :=
  l.getD (Encodable.encode (t,popName x)) 0

def hitStep (A : RationalArm d) (y : Pop d b) (v : Pop d b → ℚ) (x : Pop d b) (a : Move b) :=
  ∑ z, stepQ A x a z * (if counts z = counts y then 1 else v z)

def hitCheck (A : RationalArm d) (y : Pop d b) (n : ℕ) (l : List ℚ) :=
  ∀ x : Pop d b, hitVal l 0 x = 0 ∧ ∀ t : Fin n, ∃ a, ordered x a ∧
    hitVal l (t.val+1) x = hitStep A y (hitVal l t.val) x a

theorem hitStep_eq {x : Pop d b} {a : Move b} (ha : ordered x a)
    {v : Pop d b → ℚ} (hv : ∀ z, (v z:ℝ) = A.real.byTime b (counts y) n (counts z)) :
    (hitStep A y v x a : ℝ) = A.real.byTime b (counts y) (n+1) (counts x) := by
  have he : activeCounts x a = wCounts b (counts x) :=
    active_eq_of_order Fin.val Fin.val_injective fun i hi j hj =>
      ha i j (by simpa [act]) (by simpa [act])
  rw [Arm.byTime,← he]
  have ht := A.real.step_draw_test x a
    (fun m => if m = counts y then 1 else A.real.byTime b (counts y) n m)
  simp only [smul_eq_mul] at ht
  rw [← ht]
  simp only [hitStep,Rat.cast_sum,Rat.cast_mul,cast_stepQ,apply_ite (Rat.cast : ℚ → ℝ),
    Rat.cast_one,hv]

theorem hitCheck.sound (h : hitCheck A y n l) (x : Pop d b) :
    (hitVal l n x : ℝ) = A.real.byTime b (counts y) n (counts x) := by
  suffices ∀ t ≤ n, ∀ z, (hitVal l t z : ℝ) = A.real.byTime b (counts y) t (counts z) from
    this n le_rfl x
  intro t ht
  induction t with
  | zero => intro z; rw [(h z).1,Rat.cast_zero,Arm.byTime]
  | succ t ih =>
    intro z
    obtain ⟨a,ha,he⟩ := (h z).2 ⟨t,ht⟩
    rw [he]
    exact hitStep_eq ha (ih (by omega))

def hitExact (A : RationalArm d) (y : Pop d b) : ℕ → Pop d b → ℚ
  | 0, _ => 0
  | t+1, x => hitStep A y (hitExact A y t) x (topK Fin.val x)

theorem hitCheck.complete (A : RationalArm d) (y : Pop d b) (n : ℕ) :
    ∃ l, hitCheck A y n l := by
  let key := fun p : Fin (n+1) × Pop d b => (p.1.val,popName p.2)
  have hi : Function.Injective key := by
    intro p q he
    exact Prod.ext (Fin.ext (congrArg Prod.fst he)) (popName_inj d b (congrArg Prod.snd he))
  obtain ⟨l,hl⟩ := represent hi (fun p => hitExact A y p.1.val p.2)
  have h (t) (ht : t ≤ n) : (hitVal l t : Pop d b → ℚ) = hitExact A y t :=
    funext fun x => congrFun hl (⟨t,by omega⟩,x)
  refine ⟨l,fun x => ⟨by rw [h 0 (by omega),hitExact],fun t => ?_⟩⟩
  exact ⟨_,top_ordered x,by rw [h _ t.isLt,h _ (le_of_lt t.isLt),hitExact]⟩

namespace PR
variable {X U : Type} [Primcodable U] {u : X → U} {D N T : X → ℕ} {B : X → Budget}
  {A : ∀ i, RationalArm (D i)} {L : X → List ℚ} {x y : ∀ i, Pop (D i) (B i)} {a : ∀ i, Move (B i)}

theorem hitVal (hl : PR u L) (ht : PR u T) (hx : PR u (fun i => popName (x i))) :
    PR u (fun i => Alg.hitVal (L i) (T i) (x i)) :=
  hl.get (ht.pair hx).enc 0

theorem hitStep (hA : PR u (fun i => (A i).code)) (hn : PR u (fun i => (B i).N))
    (hl : PR u L) (ht : PR u T) (hx : PR u (fun i => popName (x i)))
    (hy : PR u (fun i => popName (y i))) (ha : PR u (fun i => moveName (a i))) :
    PR u (fun i => Alg.hitStep (A i) (y i) (Alg.hitVal (L i) (T i)) (x i) (a i)) := by
  apply (hA.dim.enumPop hn).sumQ
  intro Y V _ v s z hs hz
  have h := hA.sub s hs
  have hm := hn.sub s hs
  have he := (h.dim.countList hm hz).eq ((hA.dim.countList hn hy).sub s hs)
  exact (h.step hm (hx.sub s hs) (ha.sub s hs) hz).mul
    ((he.congr fun _ => List.ofFn_injective.eq_iff).ite (const 1)
      ((hl.sub s hs).hitVal (ht.sub s hs) hz))

theorem hitCheck (hA : PR u (fun i => (A i).code)) (hn : PR u (fun i => (B i).N))
    (hk : PR u (fun i => (B i).K)) (hy : PR u (fun i => popName (y i)))
    (hm : PR u N) (hl : PR u L) :
    Test u (fun i => Alg.hitCheck (A i) (y i) (N i) (L i)) := by
  unfold Alg.hitCheck
  apply (hA.dim.enumPop hn).all
  intro Y V _ v s x hs hx
  refine (((hl.sub s hs).hitVal (const 0) hx).eq (const 0)).and ?_
  apply (hm.sub s hs).enumFin.all
  intro Z W _ w t j ht hj
  have h := hs.sub t ht
  apply ((hn.enumMove hk).sub (s ∘ t) h).ex
  intro C F _ f r a hr ha
  let g := s ∘ t ∘ r
  have hu := h.sub r hr
  have hN := hn.sub g hu
  have hX := (hx.sub t ht).sub r hr
  have hv := hl.sub g hu
  have hJ := hj.sub r hr
  exact (hN.priority hX ha).and ((hv.hitVal (hJ.nadd (const 1)) hX).eq
    ((hA.sub g hu).hitStep hN hv hJ hX (hy.sub g hu) ha))

end PR
end Competing.Alg
