module
public import Solutions.Algorithms.Vector
public import Solutions.Algorithms.Certificate
public import Solutions.Recurrence.Mesh

/-! Finite checks on a proposed list, including weak prefix equalities
and strict inequalities for nonzero margins. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace Competing.Alg
variable {d k : ℕ}

def siteKey (p : Fin k × State d) := (p.1.val,p.2.val)

def siteTable (d k : ℕ) (l : List ℚ) (i : Fin k) : QVec d := fun j => lookup siteKey l (i,j)

def sitesR (d k : ℕ) (l : List ℚ) (i : Fin k) : V d := realVec (siteTable d k l i)

theorem site_exists (a : Fin k → QVec d) : ∃ l, siteTable d k l = a := by
  have h : Function.Injective (@siteKey d k) := by
    intro x y he
    exact Prod.ext (Fin.ext (congrArg Prod.fst he)) (Fin.ext (congrArg Prod.snd he))
  obtain ⟨l,hl⟩ := represent h (fun p => a p.1 p.2)
  exact ⟨l,funext fun i => funext fun j => congrFun hl (i,j)⟩

variable {X U : Type} [Primcodable U] {u : X → U} {D K : X → ℕ}
  {A : ∀ x, RationalArm (D x)} {q r : X → ℝ} {l : X → List ℚ}

theorem PR.site (hd : PR u D) (hl : PR u l)
    {i : ∀ x, Fin (K x)} (hi : PR u (fun x => (i x).val)) :
    VR u (fun x => sitesR (D x) (K x) (l x) (i x)) := by
  refine ⟨hd,?_⟩
  intro Y W _ v s j hs hj
  exact ((hl.sub s hs).get ((hi.sub s hs).pair hj).enc 0).qr

theorem PR.siteNames (hd : PR u D) (hk : PR u K) (hl : PR u l) :
    PR u (fun x => (List.ofFn (siteTable (D x) (K x) (l x))).map vecCode) := by
  simp only [List.map_ofFn]
  apply hk.ofFn
  intro Y W _ v s i hs hi
  apply (hd.sub s hs).ofFn
  intro Z T _ w t j ht hj
  exact (((hl.sub s hs).sub t ht).get ((hi.sub t ht).pair hj).enc 0).qname

theorem VR.margins {a : ∀ x, V (D x)} (ha : VR u a) (hq : QR u q) (hr : QR u r) :
    Test u (fun x => Margins (q x) (r x) (a x)) := by
  unfold Margins
  apply ha.1.enumFin.all
  intro Y W _ v s i hs hi
  have hx := ha.sub s hs
  have hv := hx.get hi
  have hb := hx.before hi
  have hu := hx.through hi
  have ht := hq.sub s hs
  have hp := QR.four.mul (hr.sub s hs)
  exact ((hv.eq QR.zero).or (hp.lt hv)).and (((hb.eq ht).or (hp.lt (hb.minus ht).abs)).and
    ((hu.eq ht).or (hp.lt (hu.minus ht).abs)))

theorem PR.frame (ha : PR u (fun x => (A x).code)) (hq : QR u q) (hr : QR u r)
    (hk : PR u K) (hl : PR u l) :
    Test u (fun x => (A x).real.frame (q x) (r x) (sitesR (D x) (K x) (l x))) := by
  unfold Arm.frame
  refine (QR.zero.lt hr).and (Test.and ?_ ?_)
  · apply hk.enumFin.all
    intro Y W _ v s i hs hi
    have hb := ha.sub s hs
    have hv := hl.sub s hs
    have hx := hb.dim.site hv hi
    have ht := hq.sub s hs
    have he := (hk.sub s hs).enumFin
    refine hx.valid.and ((hx.margins ht (hr.sub s hs)).and (Test.and ?_ ?_))
    · apply he.ex
      intro Z T _ w t j hw hj
      exact ((hx.fluid ht hb).sub t hw).eq ((hb.dim.sub t hw).site (hv.sub t hw) hj)
    · apply he.ex
      intro Z T _ w t j hw hj
      have hy := (hb.dim.sub t hw).site (hv.sub t hw) hj
      exact (hy.fluid (ht.sub t hw) (hb.sub t hw)).eq (hx.sub t hw)
  · apply hk.enumFin.all
    intro Y W _ v s i hs hi
    apply (hk.sub s hs).enumFin.all
    intro Z T _ w t j hw hj
    let g := s ∘ t
    have h := hs.sub t hw
    have hd := ha.dim.sub g h
    have hv := hl.sub g h
    have hi' := hi.sub t hw
    have hne := (hi'.eq hj).not.congr (q := fun p => i (t p) ≠ j p) fun _ => not_congr Fin.ext_iff.symm
    exact hne.imp (((hd.flowL.nr.add QR.four).mul (hr.sub g h)).lt
      ((hd.site hv hi').tv (hd.site hv hj)))

end Competing.Alg
