module
public import Solutions.Algorithms.Frame

/-! Check the finite directed graph on an arbitrary simplex mesh.
A table can overestimate reachability. Soundness only needs inclusion,
transitivity and separation of the diagonal from the forbidden region. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace Competing.Alg
variable {d n : ℕ}

def gridKey (x : Grid d n) := List.ofFn (fun i => (x i).val)
def gridPair (p : Grid d n × Grid d n) := (gridKey p.1,gridKey p.2)
def links (d n : ℕ) (l : List ℚ) (x y : Grid d n) := lookup gridPair l (x,y) = 1

theorem gridKey_inj (d n : ℕ) : Function.Injective (@gridKey d n) := by
  intro x y h
  exact funext fun i => Fin.ext (congrFun (List.ofFn_injective h) i)

theorem links_exists (R : Grid d n → Grid d n → Prop) : ∃ l, links d n l = R := by
  have h : Function.Injective (@gridPair d n) := by
    intro x y he
    exact Prod.ext (gridKey_inj _ _ (congrArg Prod.fst he)) (gridKey_inj _ _ (congrArg Prod.snd he))
  obtain ⟨l,hl⟩ := represent h (fun p => if R p.1 p.2 then 1 else 0)
  exact ⟨l,funext fun x => funext fun y => by simp [links,hl]⟩

namespace PR
variable {X U : Type} [Primcodable U] {u : X → U} {D K N : X → ℕ}
  {A : ∀ x, RationalArm (D x)} {q r : X → ℝ} {l w : X → List ℚ}

theorem enumGrid (hd : PR u D) (hn : PR u N) :
    Enum u (I := fun x => Grid (D x) (N x)) (fun _ => gridKey) :=
  (hn.nadd (const 1)).enumFin.word hd

theorem grid (hd : PR u D) (hn : PR u N) {p : ∀ x, Grid (D x) (N x)}
    (hp : PR u (fun x => gridKey (p x))) : VR u (fun x => Grid.pt (p x)) := by
  refine ⟨hd,?_⟩
  intro Y W _ v s i hs hi
  simp only [Grid.pt_apply]
  have h := (hp.sub s hs).getFn (a := fun y j => (p (s y) j).val) hi 0
  exact h.nr.div (hn.sub s hs).nr

theorem link (hw : PR u w) {p z : ∀ x, Grid (D x) (N x)}
    (hp : PR u (fun x => gridKey (p x))) (hz : PR u (fun x => gridKey (z x))) :
    Test u (fun x => links (D x) (N x) (w x) (p x) (z x)) :=
  (hw.get (hp.pair hz).enc 0).eq (const 1)

theorem radius (hd : PR u D) (hn : PR u N) : QR u (fun x => gridRadius (D x) (N x)) :=
  hd.nr.mul (QR.one.div (hn.nr.add QR.one))

theorem mesh (ha : PR u (fun x => (A x).code)) (hq : QR u q) (hr : QR u r)
    (hk : PR u K) (hl : PR u l) (hn : PR u N) (hw : PR u w) :
    Test u (fun x => (A x).real.mesh (q x) (r x) (sitesR (D x) (K x) (l x))
      (N x) (links (D x) (N x + 1) (w x))) := by
  have hn' := hn.nadd (const 1)
  have he := ha.dim.enumGrid hn'
  have hb := ha.dim.radius hn
  unfold Arm.mesh
  refine Test.and ?_ (Test.and ?_ ?_)
  · apply he.all
    intro Y W _ v s i hs hi
    apply (he.sub s hs).all
    intro Z T _ z t j ht hj
    let g := s ∘ t
    have h := hs.sub t ht
    have hi' := hi.sub t ht
    have hd := ha.dim.sub g h
    have hn'' := hn'.sub g h
    have hx := hd.grid hn'' hi'
    have hy := hd.grid hn'' hj
    have hb' := (hd.flowL.nr.add QR.two).mul (hb.sub g h)
    have hz := hx.fluid (hq.sub g h) (ha.sub g h)
    exact (hx.valid.and (hy.valid.and ((hy.tv hz).le hb'))).imp ((hw.sub g h).link hi' hj)
  · apply he.all
    intro Y W _ v s i hs hi
    apply (he.sub s hs).all
    intro Z T _ z t j ht hj
    apply ((he.sub s hs).sub t ht).all
    intro B C _ b a k h hk'
    have hw' := ((hw.sub s hs).sub t ht).sub a h
    have hi' := (hi.sub t ht).sub a h
    have hj' := hj.sub a h
    exact (hw'.link hi' hj').imp ((hw'.link hj' hk').imp (hw'.link hi' hk'))
  · apply he.all
    intro Y W _ v s i hs hi
    apply ((hw.sub s hs).link hi hi).imp
    apply (hk.sub s hs).enumFin.ex
    intro Z T _ z t j ht hj
    let g := s ∘ t
    have h := hs.sub t ht
    have hd := ha.dim.sub g h
    have hx := hd.grid (hn'.sub g h) (hi.sub t ht)
    have hy := hd.site (hl.sub g h) hj
    exact ((hx.tv hy).add (hb.sub g h)).lt (hr.sub g h)

end PR
end Competing.Alg
