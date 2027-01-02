module
public import Solutions.Proposition3_1

/-! Iteration at rational inputs. The recursion operates on the actual
finite vector names and works for an unbounded requested iterate. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Function
namespace Competing.Alg

variable {X U B : Type} [Primcodable U] [Primcodable B] {u : X → U}
  {d n : X → ℕ} {x : ∀ p, V (d p)} {q : X → ℝ} {A : ∀ p, RationalArm (d p)}

theorem PR.iteration {f : X → ℕ → B} (hn : PR u n)
    (hz : PR u (fun p => f p 0))
    (hs : PR (fun p : X × ℕ => (u p.1,p.2,f p.1 p.2)) (fun p => f p.1 (p.2+1))) :
    PR u (fun p => f p (n p)) := by
  obtain ⟨a,ha,ea⟩ := hz
  obtain ⟨b,hb,eb⟩ := hs
  obtain ⟨g,hg,eg⟩ := hn
  refine ⟨_,Primrec.nat_rec' hg ha (Primrec₂.mk (f := fun v t => b (v,t)) hb),fun p => ?_⟩
  simp only [eg]
  generalize n p = k
  induction k with
  | zero => exact ea p
  | succ k ih =>
    simp only [ih]
    exact eb (p,k)

def toRat := invFun (Rat.cast : ℚ → ℝ)
@[simp] theorem toRat_cast (a : ℚ) : toRat a = a := leftInverse_invFun Rat.cast_injective a

theorem QR.recover (h : QR u q) (p : X) : (toRat (q p) : ℝ) = q p := by
  obtain ⟨a,_,he⟩ := h
  rw [he,toRat_cast]

theorem QR.coded (h : QR u q) : PR u (fun p => toRat (q p)) :=
  (h.congr (fun p => (h.recover p).symm)).rational

def toVec {d : ℕ} (a : V d) : QVec d := fun i => toRat (a i)

theorem VR.recover (h : VR u x) (p : X) : realVec (toVec (x p)) = x p := by
  ext i
  have hr : PR (fun _ : Unit => 0) (fun _ => u p) := PR.const _
  exact (h.2 (fun _ => p) (fun _ => i) hr (.const i.val)).recover ()

theorem VR.coded (h : VR u x) : PR u (fun p => vecCode (toVec (x p))) := by
  apply h.1.ofFn
  intro Y W _ v s i hs hi
  exact (h.2 s i hs hi).coded.qname

theorem VR.restore (hd : PR u d) (h : PR u (fun p => vecCode (toVec (x p))))
    (he : ∀ p, realVec (toVec (x p)) = x p) : VR u x := by
  have hv := hd.vr h
  rwa [show (fun p => realVec (toVec (x p))) = x from funext he] at hv

theorem VR.iter (hx : VR u x) (hq : QR u q) (ha : PR u (fun p => (A p).code)) (hn : PR u n) :
    VR u (fun p => ((A p).real.fluid (q p))^[n p] (x p)) := by
  let y := fun p t => ((A p).real.fluid (q p))^[t] (x p)
  have ht (t : ℕ) : VR u (fun p => y p t) := by
    induction t with
    | zero => exact hx
    | succ t ih =>
      simp only [y,iterate_succ_apply']
      exact ih.fluid hq ha
  refine VR.restore hx.1 ?_ (fun p => (ht (n p)).recover p)
  apply hn.iteration (f := fun p t => vecCode (toVec (y p t))) hx.coded
  let v := fun p : X × ℕ => (u p.1,p.2,vecCode (toVec (y p.1 p.2)))
  have h := (PR.input v).fst
  have hv : VR v (fun p => y p.1 p.2) :=
    VR.restore (hx.1.sub Prod.fst h) (PR.input v).snd.snd fun p => (ht p.2).recover p.1
  simp only [y,iterate_succ_apply']
  exact (hv.fluid (hq.sub Prod.fst h) (ha.sub Prod.fst h)).coded

theorem VR.period (hx : VR u x) (hq : QR u q) (ha : PR u (fun p => (A p).code)) (hn : PR u n) :
    Test u (fun p => (A p).real.period (q p) (x p) (n p)) := by
  refine hx.valid.and (((PR.const 0).nlt hn).and (((hx.iter hq ha hn).eq hx).and ?_))
  have hm : Test u (fun p => ∀ i : Fin (n p), 0 < i.val →
      ((A p).real.fluid (q p))^[i.val] (x p) ≠ x p) := by
    apply hn.enumFin.all
    intro Y W _ v s i hs hi
    have hy := hx.sub s hs
    exact ((PR.const 0).nlt hi).imp ((hy.iter (hq.sub s hs) (ha.sub s hs) hi).eq hy).not
  exact hm.congr fun _ =>
    ⟨fun h m hp hm => h ⟨m,hm⟩ hp,fun h i hp => h _ hp i.isLt⟩

end Competing.Alg
