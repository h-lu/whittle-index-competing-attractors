module
public import Solutions.Atlas.Exist
public import Solutions.Selection.Discovery

/-! Search data for Proposition 4.3. The extra rational table names the
left endpoint for the existing grid checker. All arrows are validated. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Function
namespace Competing.Atlas
open Alg

abbrev Rows := ℕ × List ℚ × List ℚ × List ℕ
abbrev Ticket := Rows × (ℚ × ℚ) × (ℚ × ℕ) × List ℚ × List ℚ
def idx (l : Rows) (i : Fin l.1) := l.2.2.2.getD i.val 0
def permutes (l : Rows) :=
  (∀ i, idx l i < l.1) ∧ ∀ i j, idx l i = idx l j → i = j

def perm {l : Rows} (h : permutes l) : Equiv.Perm (Fin l.1) :=
  let f := fun i => (⟨idx l i,h.1 i⟩ : Fin l.1)
  have hi : Injective f := fun i j he => h.2 i j (congrArg Fin.val he)
  Equiv.ofBijective f ⟨hi,Finite.injective_iff_surjective.mp hi⟩

def read (d : ℕ) {l : Rows} (h : permutes l) : AffineList d l.1 :=
  ⟨siteTable d l.1 l.2.1,siteTable d l.1 l.2.2.1,perm h⟩

def rowCode (d : ℕ) (l : Rows) :=
  Encodable.encode (List.ofFn fun i =>
    (vecCode (siteTable d l.1 l.2.1 i),vecCode (siteTable d l.1 l.2.2.1 i),idx l i))

def segment (t : Ticket) : Segment := ⟨t.2.1.1,t.2.1.2⟩

def core {d k : ℕ} (D : Arm d) (L : AffineList d k) (a b r : ℝ) (n : ℕ)
    (v w : List ℚ) :=
  0 < r ∧ flowL d * (b-a) < gridRadius d n ∧
  (∀ i, Safe r a (L.site a i) a (L.site a i) ∧ Safe r a (L.site a i) b (L.site b i) ∧
    D.fluid a (L.site a i) = L.site a (L.perm i) ∧
    D.fluid b (L.site b i) = L.site b (L.perm i) ∧
    tv (L.site a i) (L.site b i) < r/2 ∧ L.site a i = sitesR d k v i) ∧
  (∀ i j, i ≠ j → (flowL d + 6 : ℝ)*r < tv (L.site a i) (L.site a j)) ∧
  D.mesh a (r/2) (sitesR d k v) n (links d (n+1) w)

def accept {d : ℕ} (C : Construction d) (t : Ticket) :=
  C.J.left < t.2.1.1 ∧ t.2.1.2 < C.J.right ∧
  (C.scaleQ t.2.1.1:ℝ) < boundaryLimit ∧ boundaryLimit < C.scaleQ t.2.1.2 ∧
  ∃ h : permutes t.1, core C.D (read d h) t.2.1.1 t.2.1.2 t.2.2.1.1 t.2.2.1.2 t.2.2.2.1 t.2.2.2.2

def answer (d : ℕ) (t : Ticket) := ((segment t).code,rowCode d t.1)

variable {d k : ℕ} {C : Construction d}

theorem sound (h : C.arm.good) (hj : C.J.nontrivial) (t : Ticket) (ht : accept C t)
    {c : Program} (hp : Prints c (C.arm.code,C.J.code,C.L) (answer d t)) :
    Candidate.localStructure {C with I := segment t} := by
  obtain ⟨hl,hu,ha,hb,hw,hcore⟩ := ht
  rw [C.cast_scaleQ,← C.scale_quota hj boundaryLimit,(C.scale_strict hj).lt_iff_lt] at ha hb
  have hab := ha.trans hb
  have hi : (segment t).nontrivial :=
    ⟨hj.1.trans hl,by exact_mod_cast hab,hu.trans hj.2.2⟩
  let C' := {C with I := segment t}
  let L := read d hw
  obtain ⟨hr,hg,hs,he,hm⟩ := hcore
  have hc : cell C'.D C'.I.left C'.I.right t.2.2.1.1 L t.2.2.1.2
      (links d (t.2.2.1.2+1) t.2.2.2.2) := by
    refine ⟨hr,hg,fun i => ⟨(hs i).1,(hs i).2.1,(hs i).2.2.1,(hs i).2.2.2.1,
      (hs i).2.2.2.2.1⟩,he,?_⟩
    have hh : L.site C'.I.left = sitesR d t.1.1 t.2.2.2.1 := funext fun i => (hs i).2.2.2.2.2
    rw [hh]
    exact hm
  obtain ⟨hc,hf⟩ := hc.sound (C := C') h.1 hi
  refine ⟨hi,?_,⟨ha,hb⟩,_,L,hc,hf,c,hp⟩
  intro q hq
  exact ⟨lt_of_lt_of_le (by exact_mod_cast hl) hq.1,lt_of_le_of_lt hq.2 (by exact_mod_cast hu)⟩

theorem from_list (L : AffineList d k) (a : ℚ) : ∃ v, L.site a = sitesR d k v := by
  obtain ⟨v,hv⟩ := site_exists (fun i j => L.base i j + a * L.slope i j)
  refine ⟨v,?_⟩
  ext i j
  simp [sitesR,hv,AffineList.site,realVec,vec]

theorem complete (h : C.arm.good) (hj : C.J.nontrivial)
    (hf : ∀ u ∈ C.J.closed, C.D.finiteChain u) : ∃ t, accept C t := by
  obtain ⟨hq,hi⟩ := focus hj
  obtain ⟨a,b,k,L,r,n,R,ha,hl,hu,hb,hc⟩ := exists_cell h hj hq hi hf
  have ha' := C.scale_strict hj hl
  have hb' := C.scale_strict hj hu
  rw [C.scale_quota hj,← C.cast_scaleQ] at ha' hb'
  obtain ⟨v,hv⟩ := from_list L a
  obtain ⟨w,hw⟩ := links_exists R
  obtain ⟨x,hx⟩ := site_exists L.base
  obtain ⟨y,hy⟩ := site_exists L.slope
  let l : Rows := (k,x,y,List.ofFn fun i => (L.perm i).val)
  have hi (i : Fin k) : idx l i = (L.perm i).val := by
    simp [idx,l,List.getD_eq_getElem?_getD]
  have hp : permutes l :=
    ⟨fun i => (hi i).symm ▸ (L.perm i).isLt,
      fun i j he => L.perm.injective (Fin.ext ((hi i).symm.trans (he.trans (hi j))))⟩
  have he : read d hp = L := by
    have hf : perm hp = L.perm := Equiv.ext fun i => Fin.ext (hi i)
    unfold read
    rw [hf]
    change AffineList.mk (siteTable d k x) (siteTable d k y) L.perm = L
    rw [hx,hy]
  refine ⟨(l,(a,b),(r,n),v,w),ha,hb,ha',hb',hp,?_⟩
  change core C.D (read d hp) a b r n v w
  rw [he]
  obtain ⟨hr,hg,hs,he,hm⟩ := hc
  refine ⟨hr,hg,fun i => ⟨(hs i).1,(hs i).2.1,(hs i).2.2.1,(hs i).2.2.2.1,
    (hs i).2.2.2.2,congrFun hv i⟩,he,?_⟩
  rw [hw,← hv]
  exact hm

end Competing.Atlas
