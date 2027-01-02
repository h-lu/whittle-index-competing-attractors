module
public import Solutions.Compiler.Execute

/-! Hardwire the initial register by a chain of increment blocks and
pad by an independent chain of unreachable rows. No source evaluation
appears in the translator. -/
@[expose] public section
set_option autoImplicit false
namespace Competing.Tape.Block
open Alg

def first (c : Code) (b e k : ℕ) :=
  if k = 0 then e else b + (k-1)*space c

def chain (c : Code) (b e : ℕ) : ℕ → Table
  | 0 => []
  | k+1 => chain c b e k ++ make c (b+k*space c) (first c b e k)

theorem chain_span (c : Code) (b e k : ℕ) : Span b (k*space c) (chain c b e k) := by
  induction k with
  | zero => rw [zero_mul];exact Span.nil _
  | succ k ih =>
    rw [Nat.succ_mul,chain]
    exact ih.append (make_span _ _ _)

theorem first_succ (c b e k) : first c b e (k+1) = b+k*space c := by simp [first]

def base (p : Code) := 1 + space p

def bundle (p c : Code) (k m : ℕ) : Table :=
  entry (first c (base p) 1 k) ++
    (make p 1 1 ++ (chain c (base p) 1 k ++
      chain .idle (base p+k*space c) 1 m))

theorem bundle_span (p c : Code) (k m : ℕ) :
    Span 0 (1+(space p+(k*space c+m*space .idle))) (bundle p c k m) :=
  (page_span _ _ _ _ _).append ((make_span p 1 1).append
    ((chain_span c (base p) 1 k).append (chain_span .idle _ 1 m)))

def build (p c : Code) (k m : ℕ) := index (bundle p c k m)
theorem build_gt (p c : Code) (k m : ℕ) : m < build p c k m := by
  apply lt_of_le_of_lt _ (index_gt _)
  apply le_trans _ (bundle_span _ _ _ _).size
  rw [space,mul_one]
  omega

theorem decode_build (p c : Code) (k m : ℕ) :
    decode (build p c k m) = bundle p c k m := decode_index (bundle_span _ _ _ _)

variable {X : Type} [Primcodable X] {b e k : X → ℕ}

theorem pr_first (c : Code) (hb : PR id b) (he : PR id e) (hk : PR id k) :
    PR id (fun x => first c (b x) (e x) (k x)) :=
  (hk.eq (.const 0)).ite he
    (hb.nadd ((hk.nsub (.const 1)).nmul (.const (space c))))

theorem pr_chain (c : Code) (e : ℕ) : Primrec₂ (fun b k => chain c b e k) := by
  refine recSteps _ (fun _ => []) (fun b v => v.2 ++
    make c (b+v.1*space c) (first c b e v.1))
    (Primrec.const _) (Primrec₂.mk ?_) (fun _ => rfl) (fun _ _ => rfl)
  have p := PR.input (id : ℕ × ℕ × Table → _)
  exact (p.snd.snd.append (pr_make c (p.fst.nadd (p.snd.fst.nmul (.const (space c))))
    (pr_first c p.fst (.const e) p.snd.fst))).direct

theorem pr_bundle (p c : Code) : Primrec₂ (bundle p c) := by
  have z := PR.input (id : ℕ × ℕ → _)
  have a := pr_first c (.const (base p)) (.const 1) z.fst
  have c1 := (PR.const (base p)).bin z.fst (pr_chain c 1)
  have c2 := ((PR.const (base p)).nadd (z.fst.nmul (.const (space c)))).bin
    z.snd (pr_chain .idle 1)
  have en : PR id (fun x : ℕ × ℕ => entry (first c (base p) 1 x.1)) :=
    pr_page _ _ _ (.const 0) (z := fun (x : ℕ × ℕ) _ => first c (base p) 1 x.1) (fun _ => a)
  exact Primrec₂.mk (en.append ((PR.const (make p 1 1)).append (c1.append c2))).direct

theorem pr_translator (p c : Code) :
    Primrec (fun z : Program × ℕ => build p c (boot z.1) z.2) :=
  pr_index.comp ((pr_bundle p c).comp (pr_boot.comp Primrec.fst) Primrec.snd)

theorem load {m : ℕ} (hm : 0 < m) (b e k : ℕ) {t : Table} (hk : t.Pairwise separate)
    (ht : chain (add m 0) b e k ⊆ t)
    {a : Config} {x : Counter.Store}
    (ha : Fits a (first (add m 0) b e k) (mem m x) 0 []) :
    ∃ c y, Reach t a c ∧ Fits c e (mem m y) 0 [] ∧ y 0 = x 0 + k := by
  induction k generalizing a x with
  | zero => exact ⟨a,x,Reach.refl _ _,ha,rfl⟩
  | succ k ih =>
    rw [chain] at ht
    rw [first_succ] at ha
    obtain ⟨c,hc,fc⟩ := (add_ok hm x).execute hk (subR ht) ha
    obtain ⟨d,y,hd,fd,hy⟩ := ih (subL ht) fc
    exact ⟨d,y,hc.trans hd,fd,by rw [hy,Counter.up,Counter.get_set];omega⟩

theorem booted (p : Code) (m k r n : ℕ) (hm : 0 < m) :
    let t := bundle p (add m 0) k r
    ∃ c y, Reach t (start n) c ∧ Fits c 1 (mem m y) 0 [] ∧ y 0 = k := by
  let t := bundle p (add m 0) k r
  have ht : t ⊆ t := List.Subset.refl _
  have hk := (bundle_span p (add m 0) k r).keys
  have h := init m n hk (subL ht)
  obtain ⟨c,y,hc,fc,hy⟩ := load hm _ _ k hk (subL (subR (subR ht))) h
  exact ⟨c,y,(Reach.one _ _).trans hc,fc,by simpa [zeros] using hy⟩

end Competing.Tape.Block
