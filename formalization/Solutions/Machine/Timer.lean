module
public import Solutions.Machine.Sum

/-! The three phases of one stage. The first phase makes the unary
counter 2^(s²) by s² doublings. The second phase allows exactly that
many ticks to prepare the word. The third holds each bit s times. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Function
namespace Competing.Calendar.Machine
namespace Timer


abbrev Base := ℕ × Analog
abbrev Grow := Base × (ℕ × ℕ) × ℕ × ℕ
abbrev Load := Base × ℕ × ℕ × selector.State
abbrev Play := Base × (Analog × ℕ) × (ℕ × ℕ) × Analog × ℕ
abbrev Clock := Grow ⊕ Load ⊕ Play

def beginStage (u : Base) : Clock :=
  .inl (u,(u.1-1,u.1-1),1,0)

def grow (p : Grow) : Clock :=
  let (u,(i,j),a,b) := p
  if decide (0 < a) then .inl (u,(i,j),a-1,b+2) else
  if decide (0 < j) then .inl (u,(i,j-1),b,0) else
  if decide (0 < i) then .inl (u,(i-1,u.1-1),b,0) else
    .inr (.inl (u,b,b,selector.start u))

def showWord (p : Play) : Clock := .inr (.inr p)
def first (u : Base) (c : Analog) (n : ℕ) :=
  showWord (u,(c,n),(2,u.1-1),c,u.1-1)

def load (p : Load) : Clock :=
  let (u,n,m,v) := p
  if decide (0 < m) then .inr (.inl (u,n,m-1,selector.tick v)) else
  first u (selector.out v) (n-1)

def pop (a : Analog) := affine 2 (-1) a
def head (a : Analog) := affine 2 0 a
def invert (a : Analog) := affine (-1) 1 a

def play (p : Play) : Clock :=
  let (u,(c,n),(b,k),a,d) := p
  if decide (0 < d) then showWord (u,(c,n),(b,k),a,d-1) else
  if decide (0 < b) then showWord (u,(c,n),(b-1,k),a,u.1-1) else
  if decide (0 < k) then showWord (u,(c,n),(0,k-1),pop a,u.1-1) else
  if decide (0 < n) then first u c (n-1) else beginStage (u.1+1,u.2)

def next : Clock → Clock := Sum.elim grow (Sum.elim load play)
def start (u : Analog) := beginStage (1,u)

def digit (b : ℕ) (a : Analog) :=
  if decide (0 < b) then (if decide (0 < b-1) then clip 1 else clip 0)
  else head a

def signal (p : Play) : Analog × Analog :=
  let a := digit p.2.2.1.1 p.2.2.2.1
  (invert a,a)

def outputs : Clock → Analog × Analog :=
  Sum.elim (fun _ => (clip 0,clip 0)) (Sum.elim (fun _ => (clip 0,clip 0)) signal)

theorem begin_simple : Simple beginStage := by
  have h : Simple (fun x : Base => x.1-1) := Simple.fst.dec
  exact (Simple.id.pair ((h.pair h).pair ((Simple.nat 1).pair (Simple.nat 0)))).inl

theorem grow_simple : Simple grow := by
  have z : Simple (fun x : Grow => x) := .id
  have u := z.left
  have i := z.right.left.left
  have j := z.right.left.right
  have a := z.right.right.left
  have b := z.right.right.right
  have init := b.pair (Simple.nat 0)
  exact a.pos.branch (u.pair ((i.pair j).pair (a.dec.pair b.inc.inc))).inl
    (j.pos.branch (u.pair ((i.pair j.dec).pair init)).inl
      (i.pos.branch (u.pair ((i.dec.pair u.left.dec).pair init)).inl
        (u.pair (b.pair (b.pair (selector.initial.comp u)))).inl.inr))

theorem first_simple {X : Type} [Reg X] {f : X → Base} {c : X → Analog} {n : X → ℕ}
    (hf : Simple f) (hc : Simple c) (hn : Simple n) :
    Simple (fun x => first (f x) (c x) (n x)) :=
  (hf.pair ((hc.pair hn).pair (((Simple.nat 2).pair hf.left.dec).pair
    (hc.pair hf.left.dec)))).inr.inr

theorem load_simple : Simple load := by
  have z : Simple (fun x : Load => x) := .id
  have u := z.left
  have n := z.right.left
  have m := z.right.right.left
  have v := z.right.right.right
  exact m.pos.branch (u.pair (n.pair (m.dec.pair (selector.transition.comp v)))).inl.inr
    (first_simple u (selector.emit.comp v) n.dec)

theorem play_simple : Simple play := by
  have z : Simple (fun x : Play => x) := .id
  have u := z.left
  have c := z.right.left.left
  have n := z.right.left.right
  have b := z.right.right.left.left
  have k := z.right.right.left.right
  have a := z.right.right.right.left
  have d := z.right.right.right.right
  have h := c.pair n
  exact d.pos.branch (u.pair (h.pair ((b.pair k).pair (a.pair d.dec)))).inr.inr
    (b.pos.branch (u.pair (h.pair ((b.dec.pair k).pair (a.pair u.left.dec)))).inr.inr
      (k.pos.branch (u.pair (h.pair (((Simple.nat 0).pair k.dec).pair
        ((a.affine 2 (-1)).pair u.left.dec)))).inr.inr
        (n.pos.branch (first_simple u c n.dec) (begin_simple.comp (u.left.inc.pair u.right)))))

theorem next_simple : Simple next := grow_simple.sum (load_simple.sum play_simple)
theorem start_simple : Simple start := begin_simple.comp ((Simple.nat 1).pair Simple.id)

theorem outputs_simple : Simple outputs := by
  have z : Simple (fun x : Play => x) := .id
  have b := z.right.right.left.left
  have a := z.right.right.right.left
  have one {X : Type} [Reg X] : Simple (fun _ : X => clip 1) := by simpa using Simple.constant (X := X) 1
  have zero {X : Type} [Reg X] : Simple (fun _ : X => clip 0) := by simpa using Simple.constant (X := X) 0
  have h := b.pos.branch (b.dec.pos.branch one zero) (a.affine 2 0)
  exact (zero.pair zero).sum ((zero.pair zero).sum ((h.affine (-1) 1).pair h))

end Timer
end Competing.Calendar.Machine
