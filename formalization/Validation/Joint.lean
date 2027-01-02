module
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Computability.Reduce
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
/-! Joint challenge after Haibo Lu. Exact declarations in dependency order. See NOTICE. -/
@[expose] public section
set_option autoImplicit false
namespace Competing
namespace Tape
abbrev Bits := List Bool
def bits (n : ℕ) : Bits :=
  if n = 0 then [false] else ((Nat.digits 2 n).reverse.map (· == 1))
def numeral (w : Bits) : ℕ := w.foldl (fun n b => 2*n + b.toNat) 0
def readNat (w : Bits) : Option (ℕ × Bits) := do
  let k := (w.takeWhile id).length
  guard (0 < k && 2*k+1 ≤ w.length)
  let body := (w.drop (k+1)).take k
  let n := numeral body
  guard (bits n == body)
  return (n, w.drop (2*k+1))
structure Instruction where
  state : ℕ
  scanned : ℕ
  write : ℕ
  direction : ℕ
  next : ℕ
  emit : ℕ
  deriving Repr, DecidableEq
abbrev Table := List Instruction
def readRow (w : Bits) : Option (Instruction × Bits) := do
  let (s, w) ← readNat w
  let (a, w) ← readNat w
  let (b, w) ← readNat w
  let (m, w) ← readNat w
  let (t, w) ← readNat w
  let (o, w) ← readNat w
  guard (a < 4 && b < 4 && m < 3 && o < 3)
  return (⟨s,a,b,m,t,o⟩, w)
def rows : ℕ → Bits → Option Table
  | 0, w => if w.isEmpty then some [] else none
  | k+1, w => do
      let (a, rest) ← readRow w
      let more ← rows k rest
      guard (!more.any fun b => a.state == b.state && a.scanned == b.scanned)
      return a :: more
def decode (e : ℕ) : Table :=
  if e = 0 then [] else
    match readNat (bits e).tail with
    | none => []
    | some (n, w) => if n ≤ w.length then (rows n w).getD [] else []
structure Config where
  state : ℕ
  left : List ℕ
  right : List ℕ
  output : Bits
  deriving Repr
def start (e : ℕ) : Config :=
  ⟨0, [], ((bits e).map fun b => 1 + b.toNat) ++ [3], []⟩
def step (T : Table) (x : Config) : Config :=
  match T.find? (fun r => r.state == x.state && r.scanned == x.right.headD 0) with
  | none => x
  | some r =>
    let (l, w) := match r.direction with
      | 0 => (x.left.tail, x.left.headD 0 :: r.write :: x.right.tail)
      | 1 => (x.left, r.write :: x.right.tail)
      | _ => (r.write :: x.left, x.right.tail)
    let out := if r.emit = 0 then x.output else x.output ++ [r.emit == 2]
    ⟨r.next, l, w, out⟩
def run (T : Table) (x : Config) : ℕ → Config
  | 0 => x
  | n+1 => step T (run T x n)
def readTarget (w : Bits) : Option (ℚ × Bits) := do
  let (a, w) ← readNat w
  let (b, w) ← readNat w
  guard (0 < b && a ≤ b)
  return ((a : ℚ) / b, w)
def parse : ℕ → Bits → List ℚ
  | 0, _ => []
  | n+1, w =>
    match readTarget w with
    | none => []
    | some (v, rest) => v :: parse n rest
def complete (e s : ℕ) : List ℚ :=
  let w := (run (decode e) (start e) s).output
  parse w.length w
def serve (s : ℕ) (targets : List ℚ) (x : ℚ × ℕ) : ℚ × ℕ :=
  match targets[x.2]? with
  | none => x
  | some v =>
    let h := max (x.1 - 1/(s : ℚ)) (min v (x.1 + 1/(s : ℚ)))
    (h, if h = v then x.2 + 1 else x.2)
def queue (e : ℕ) : ℕ → ℚ × ℕ
  | 0 => (0,0)
  | s+1 => serve (s+1) (complete e (s+1)) (queue e s)
def h (e s : ℕ) : ℚ := if e = 0 then 0 else (queue e s).1
end Tape
noncomputable section
open Filter Topology Encodable
open scoped Classical
variable {d k : ℕ}
abbrev State (d : ℕ) := Fin d
abbrev V (d : ℕ) := EuclideanSpace ℝ (State d)
abbrev Mat (d : ℕ) := Matrix (State d) (State d) ℝ
def vec (x : State d → ℝ) : V d := WithLp.toLp (↑(2 : ℕ)) x
def dot (x y : V d) : ℝ := ∑ i, x i * y i
def mass (x : V d) : ℝ := ∑ i, x i
def simplex (x : V d) : Prop := (∀ i, 0 ≤ x i) ∧ mass x = 1
structure Arm (d : ℕ) where
  P : Bool → Mat d
  r : Bool → State d → ℝ
abbrev Rule (d : ℕ) := State d → Bool
def bit (a : Bool) : ℝ := if a then 1 else 0
namespace Arm
variable (D : Arm d)
def row (i : State d) (a : Bool) : V d := vec (D.P a i)
def transition (f : Rule d) : Mat d := Matrix.of fun i k => D.P (f i) i k
def Stochastic : Prop := 0 < d ∧ ∀ i a, simplex (D.row i a)
def Recurrent : Prop := ∀ f, ∃ n : ℕ, 0 < n ∧ ∀ i k, 0 < (D.transition f ^ n) i k
def charged (ν : ℝ) (h : V d) (i : State d) (a : Bool) : ℝ :=
  D.r a i - ν * bit a + dot (D.row i a) h
def Bellman (ν : ℝ) (z : ℝ × V d) : Prop :=
  (∀ i : State d, i.val = 0 → z.2 i = 0) ∧
  ∀ i, z.1 + z.2 i = max (D.charged ν z.2 i false) (D.charged ν z.2 i true)
def optimalAction (ν : ℝ) (i : State d) (a : Bool) : Prop :=
  ∃ z, D.Bellman ν z ∧ z.1 + z.2 i = D.charged ν z.2 i a
def Indexable : Prop := ∀ ν ν' : ℝ, ν < ν' → ∀ i,
  D.optimalAction ν i false → D.optimalAction ν' i false
def index (i : State d) : ℝ := sInf {ν | D.optimalAction ν i false}
def Standard : Prop := D.Stochastic ∧ D.Recurrent ∧ D.Indexable ∧ Antitone D.index
def gh (ν : ℝ) : ℝ × V d := Classical.epsilon (D.Bellman ν)
def slack (ν : ℝ) (i : State d) (a : Bool) : ℝ :=
  (D.gh ν).1 + (D.gh ν).2 i - D.charged ν (D.gh ν).2 i a
def feasibleLP (α : ℝ) (z : State d → Bool → ℝ) : Prop :=
  (∀ i a, 0 ≤ z i a) ∧ (∀ k, ∑ a, z k a = ∑ i, ∑ a, z i a * D.P a i k) ∧
  (∑ i, ∑ a, z i a) = 1 ∧ (∑ i, z i true) = α
def payoffLP (z : State d → Bool → ℝ) : ℝ := ∑ i, ∑ a, z i a * D.r a i
def relaxed (α : ℝ) : ℝ := sSup (D.payoffLP '' {z | D.feasibleLP α z})
def allocation (α : ℝ) (m : V d) (i : State d) : ℝ :=
  min (m i) (max (α - ∑ k ∈ Finset.Iio i, m k) 0)
def fluid (α : ℝ) (m : V d) : V d :=
  ∑ i, ((m i - allocation α m i) • D.row i false + allocation α m i • D.row i true)
def priorityReward (α : ℝ) (m : V d) : ℝ :=
  ∑ i, ((m i - allocation α m i) * D.r false i + allocation α m i * D.r true i)
def Fixed (q : ℝ) (p : V d) : Prop :=
  0 < q ∧ q < 1 ∧ simplex p ∧ D.fluid q p = p
end Arm
structure Budget where
  N : ℕ
  K : ℕ
  pos : 0 < K
  lt : K < N
namespace Budget
variable (b : Budget)
def alpha : ℝ := (b.K : ℝ) / b.N
end Budget
variable {b : Budget}
abbrev Pop (d : ℕ) (b : Budget) := Fin b.N → State d
abbrev Move (b : Budget) := {a : Finset (Fin b.N) // a.card = b.K}
abbrev Past (d : ℕ) (b : Budget) := List (Pop d b × Move b)
abbrev Initial (d : ℕ) (b : Budget) := PMF (Pop d b)
abbrev Policy (d : ℕ) (b : Budget) := Past d b → Pop d b → PMF (Move b)
def act (a : Move b) (l : Fin b.N) : Bool := decide (l ∈ a.val)
def topK (rank : State d → ℕ) (x : Pop d b) : Move b :=
  let order := (List.finRange b.N).mergeSort (fun l r => decide (rank (x l) ≤ rank (x r)))
  ⟨(order.take b.K).toFinset, by
    have h : order.Nodup := (List.nodup_finRange _).mergeSort
    rw [List.toFinset_card_of_nodup (h.sublist (List.take_sublist ..)), List.length_take]
    simp [order, Nat.min_eq_left b.lt.le]⟩
def priority (rank : State d → ℕ) : Policy d b := fun _ x => PMF.pure (topK rank x)
def wip : Policy d b := priority Fin.val
abbrev Counts (d : ℕ) := State d → ℕ
def counts (x : Pop d b) : Counts d := fun i => (Finset.univ.filter (x · = i)).card
def activeCounts (x : Pop d b) (a : Move b) : Counts d :=
  fun i => (a.val.filter (x · = i)).card
def proportions (b : Budget) (m : Counts d) : V d := vec fun i => (m i : ℝ) / b.N
def ValidCounts (b : Budget) (m : Counts d) : Prop := ∑ i, m i = b.N
def Feasible (b : Budget) (m l : Counts d) : Prop :=
  ValidCounts b m ∧ (∀ i, l i ≤ m i) ∧ (∑ i, l i) = b.K
def byRank (b : Budget) (rank : State d → ℕ) (m : Counts d) : Counts d :=
  fun i => min (m i) (b.K - ∑ k ∈ Finset.univ.filter (fun k => rank k < rank i), m k)
def wCounts (b : Budget) (m : Counts d) : Counts d := byRank b Fin.val m
def groupSize (m l : Counts d) (i : State d) (a : Bool) : ℕ :=
  if a then l i else m i - l i
abbrev Draws (m l : Counts d) :=
  (i : State d) → (a : Bool) → Fin (groupSize m l i a) → State d
def destinations {m l : Counts d} (y : Draws m l) : Counts d := fun k =>
  ∑ i, ∑ a, (Finset.univ.filter (fun r => y i a r = k)).card
namespace Arm
variable (D : Arm d)
def step (x : Pop d b) (a : Move b) (y : Pop d b) : ℝ :=
  ∏ l, D.P (act a l) (x l) (y l)
def reward (x : Pop d b) (a : Move b) : ℝ :=
  (∑ l, D.r (act a l) (x l)) / b.N
def run (π : Policy d b) (test : Past d b → Pop d b → ℝ) :
    ℕ → Past d b → Pop d b → ℝ
  | 0, h, x => test h x
  | n+1, h, x => ∑ a : Move b, (π h x a).toReal *
      ∑ y : Pop d b, D.step x a y * run π test n ((x,a) :: h) y
def expect (π : Policy d b) (ι : Initial d b) (n : ℕ)
    (test : Past d b → Pop d b → ℝ) : ℝ :=
  ∑ x, (ι x).toReal * D.run π test n [] x
def meanReward (π : Policy d b) (ι : Initial d b) (n : ℕ) : ℝ :=
  D.expect π ι n fun h x => ∑ a, (π h x a).toReal * D.reward x a
def cesaro (π : Policy d b) (ι : Initial d b) (n : ℕ) : ℝ :=
  (∑ k ∈ Finset.range n, D.meanReward π ι k) / n
def upper (π : Policy d b) (ι : Initial d b) : ℝ := limsup (D.cesaro π ι) atTop
def hard (b : Budget) (ι : Initial d b) : ℝ := ⨆ π : Policy d b, D.upper π ι
def wValue (b : Budget) (ι : Initial d b) : ℝ := D.upper wip ι
def lossOpt (b : Budget) (ι : Initial d b) : ℝ := D.relaxed b.alpha - D.hard b ι
def gap (b : Budget) (ι : Initial d b) : ℝ := D.hard b ι - D.wValue b ι
def orderValue (rank : State d → ℕ) (b : Budget) (ι : Initial d b) : ℝ :=
  D.upper (priority rank) ι
def drawWeight {m l : Counts d} (y : Draws m l) : ℝ :=
  ∏ i, ∏ a, ∏ r, D.P a i (y i a r)
def countStep (m l m' : Counts d) : ℝ :=
  ∑ y : Draws m l, if destinations y = m' then D.drawWeight y else 0
end Arm
abbrev QCode := ℤ × ℕ
def nameQ (q : ℚ) : QCode := (q.num, q.den - 1)
def readQ (s : QCode) : ℚ := (s.1 : ℚ) / ((s.2 : ℚ) + 1)
abbrev Program := Nat.Partrec.Code
def Prints {α β : Type} [Primcodable α] [Primcodable β] (c : Program) (x : α) (y : β) : Prop :=
  encode y ∈ c.eval (encode x)
def Halts {α : Type} [Primcodable α] (c : Program) (x : α) : Prop :=
  (c.eval (encode x)).Dom
structure Segment where
  left : ℚ
  right : ℚ
def Segment.closed (I : Segment) : Set ℝ := Set.Icc (I.left : ℝ) I.right
def Segment.inside (I : Segment) : Set ℝ := Set.Ioo (I.left : ℝ) I.right
def Segment.nontrivial (I : Segment) : Prop := 0 < I.left ∧ I.left < I.right ∧ I.right < 1
def Segment.code (I : Segment) : QCode × QCode := (nameQ I.left, nameQ I.right)
def Segment.valid (I : Segment) (s : QCode) : Prop :=
  nameQ (readQ s) = s ∧ (readQ s : ℝ) ∈ I.closed
abbrev QVec (d : ℕ) := State d → ℚ
abbrev VecCode := List QCode
def realVec (x : QVec d) : V d := vec fun i => (x i : ℝ)
def vecCode (x : QVec d) : VecCode := List.ofFn fun i => nameQ (x i)
def tv (x y : V d) : ℝ := (∑ i, |x i - y i|) / 2
structure RationalArm (d : ℕ) where
  transition : Bool → State d → State d → ℚ
  reward : Bool → State d → ℚ
def RationalArm.real (A : RationalArm d) : Arm d where
  P a i j := A.transition a i j
  r a i := A.reward a i
def RationalArm.code (A : RationalArm d) : ℕ :=
  encode (d, [false, true].map fun a =>
    (List.ofFn fun i => vecCode (A.transition a i), vecCode (A.reward a)))
def Arm.strict (D : Arm d) : Prop :=
  ∀ (ν : ℝ) (i : State d), (D.optimalAction ν i false ↔ D.index i ≤ ν) ∧
    (D.optimalAction ν i true ↔ ν ≤ D.index i)
def RationalArm.good (A : RationalArm d) : Prop :=
  A.real.Stochastic ∧ (∀ a i j, 0 < A.transition a i j) ∧
  A.real.strict ∧ StrictAnti A.real.index
def Arm.bounded (D : Arm d) : Prop :=
  ∃ M : ℝ, ∀ a i, |D.r a i| ≤ M
abbrev Occupation (d : ℕ) := State d → Bool → ℝ
def z (q : ℝ) (x : V d) : Occupation d := fun i a =>
  if a then Arm.allocation q x i else x i - Arm.allocation q x i
def splitAt (q : ℝ) (x : V d) (i : State d) : Prop :=
  0 < z q x i false ∧ 0 < z q x i true
def Arm.supporting (D : Arm d) (q ν : ℝ) : Prop :=
  ∀ u ∈ Set.Icc (0 : ℝ) 1, D.relaxed u ≤ D.relaxed q + ν * (u - q)
abbrev Starts (d : ℕ) := (b : Budget) → Initial d b
abbrev Sizes := ℕ → Budget
def full (B : Sizes) : Prop := ∀ᶠ n in atTop, (B n).N = n
def along (B : Sizes) (q : ℝ) : Prop :=
  Tendsto (fun n => (B n).N) atTop atTop ∧
  Tendsto (fun n => (B n).alpha) atTop (𝓝 q)
def budget (N K : ℕ) : Budget :=
  if h : 0 < K ∧ K < N then ⟨N, K, h.1, h.2⟩ else ⟨2, 1, by decide, by decide⟩
def multiples (q : ℚ) : Sizes := fun n =>
  budget ((n+1)*q.den) ((n+1)*q.num.toNat)
def gapSeq (D : Arm d) (ι : Starts d) (B : Sizes) : ℕ → ℝ :=
  fun n => D.gap (B n) (ι (B n))
def rewardSeq (D : Arm d) (ι : Starts d) (B : Sizes) : ℕ → ℝ :=
  fun n => D.wValue (B n) (ι (B n))
def uniformLarge (S : Set ℝ) (p : Budget → Prop) : Prop :=
  ∃ N₀ : ℕ, ∀ b : Budget, N₀ ≤ b.N → b.alpha ∈ S → p b
def expSmall (B : Sizes) (x : ℕ → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, x n ≤ Real.exp (-c * (B n).N)
def relative (ε actual target : ℝ) : Prop := |actual - target| ≤ ε * target
abbrev Orbit (d : ℕ) := Finset (V d)
def Arm.chain (D : Arm d) (q : ℝ) (x : V d) : Prop :=
  simplex x ∧ ∀ ε : ℝ, 0 < ε →
    ∃ (n : ℕ) (p : ℕ → V d), 0 < n ∧ p 0 = x ∧ p n = x ∧
      ∀ k < n, simplex (p k) ∧ tv (p (k+1)) (D.fluid q (p k)) ≤ ε
def Arm.finiteChain (D : Arm d) (q : ℝ) : Prop := {x | D.chain q x}.Finite
def Arm.period (D : Arm d) (q : ℝ) (x : V d) (n : ℕ) : Prop :=
  simplex x ∧ 0 < n ∧ (D.fluid q)^[n] x = x ∧
  ∀ m : ℕ, 0 < m → m < n → (D.fluid q)^[m] x ≠ x
def Arm.sites (D : Arm d) (q : ℝ) (x : V d) (n : ℕ) : Orbit d :=
  (Finset.range n).image (fun k => (D.fluid q)^[k] x)
def Arm.orbit (D : Arm d) (q : ℝ) (E : Orbit d) : Prop :=
  ∃ x n, D.period q x n ∧ E = D.sites q x n
def Arm.approachesCycle (D : Arm d) (q : ℝ) : Prop :=
  ∀ x, simplex x → ∃ y n, D.period q y n ∧
    Tendsto (fun k => tv ((D.fluid q)^[k] x) ((D.fluid q)^[k] y)) atTop (𝓝 0)
def Arm.orbitLoss (D : Arm d) (q : ℝ) (E : Orbit d) : ℝ :=
  D.relaxed q - (∑ x ∈ E, D.priorityReward q x) / E.card
def Arm.attracting (D : Arm d) (q : ℝ) (E : Orbit d) : Prop :=
  D.orbit q E ∧ ∃ r : ℝ, 0 < r ∧ ∀ y ∈ E, ∀ x, simplex x → tv x y < r →
    Tendsto (fun k => tv ((D.fluid q)^[k] x) ((D.fluid q)^[k] y)) atTop (𝓝 0)
def Arm.visitAverage (D : Arm d) (b : Budget) (ι : Initial d b)
    (S : Counts d → Prop) (T : ℕ) : ℝ :=
  (∑ t ∈ Finset.range T, D.expect wip ι t fun _ x => if S (counts x) then 1 else 0) / T
def Arm.μ (D : Arm d) (b : Budget) (ι : Initial d b) (S : Counts d → Prop) : ℝ :=
  limUnder atTop (D.visitAverage b ι S)
def Arm.atom (D : Arm d) (b : Budget) (ι : Initial d b) (m : Counts d) : ℝ :=
  D.μ b ι (· = m)
def Arm.badMass (D : Arm d) (b : Budget) (ν : ℝ) (m : Counts d) : ℝ :=
  ∑ i, ∑ a, if 0 < D.slack ν i a then z b.alpha (proportions b m) i a else 0
def Arm.phaseConclusion (D : Arm d) (q : ℝ) : Prop :=
  (∀ x, D.chain q x ↔ ∃ n, D.period q x n) ∧ D.approachesCycle q
structure AffineList (d k : ℕ) where
  base : Fin k → QVec d
  slope : Fin k → QVec d
  perm : Equiv.Perm (Fin k)
def AffineList.site (L : AffineList d k) (q : ℝ) (j : Fin k) : V d :=
  realVec (L.base j) + q • realVec (L.slope j)
def AffineList.code (L : AffineList d k) : ℕ :=
  Encodable.encode (List.ofFn fun j =>
    (vecCode (L.base j), vecCode (L.slope j), (L.perm j).val))
def AffineList.complete (L : AffineList d k) (D : Arm d) (I : Segment) : Prop :=
  ∀ q ∈ I.closed, Function.Injective (L.site q) ∧
    (∀ x, D.chain q x ↔ ∃ j, L.site q j = x) ∧
    ∀ j, D.fluid q (L.site q j) = L.site q (L.perm j)
inductive Domain (d : ℕ)
  | point (q : ℚ)
  | band (I : Segment) {k : ℕ} (L : AffineList d k)
def Domain.set : Domain d → Set ℝ
  | .point q => {(q : ℝ)}
  | .band I _ => I.closed
def Domain.valid (D : Arm d) : Domain d → Prop
  | .point q => 0 < q ∧ q < 1 ∧ D.finiteChain q
  | .band I L => 0 < I.left ∧ I.left ≤ I.right ∧ I.right < 1 ∧ L.complete D I
def Domain.code : Domain d → ℕ
  | .point q => Nat.pair 0 (Encodable.encode (nameQ q))
  | .band I L => Nat.pair 1 (Encodable.encode (I.code, L.code))
def inDomain (D : Arm d) (q : ℝ) : Prop :=
  ∃ R : Domain d, R.valid D ∧ q ∈ R.set
def kl (v w : V d) : ℝ :=
  ∑ j, if 0 < v j then v j * Real.log (v j / w j) else 0
namespace Arm
variable (D : Arm d)
def oneCost (q : ℝ) (x y : V d) : ℝ :=
  sInf {c | ∃ v : State d → Bool → V d,
    (∀ i a, simplex (v i a)) ∧ (∑ i, ∑ a, z q x i a • v i a) = y ∧
    c = ∑ i, ∑ a, z q x i a * kl (v i a) (D.row i a)}
def passage (q : ℝ) (x y : V d) : ℝ :=
  sInf {c | ∃ (n : ℕ) (p : ℕ → V d),
    0 < n ∧ p 0 = x ∧ p n = y ∧ (∀ j ≤ n, simplex (p j)) ∧
    c = ∑ j ∈ Finset.range n, D.oneCost q (p j) (p (j+1))}
def between (q : ℝ) (E F : Orbit d) : ℝ :=
  sInf {c | ∃ x ∈ E, ∃ y ∈ F, c = D.passage q x y}
def arc (q : ℝ) (E F : Orbit d) : ℝ :=
  if E = F then 0 else D.between q E F
def tree (q : ℝ) (E : Orbit d) : ℝ :=
  sInf {c | ∃ (S : Finset (Orbit d)) (f : Orbit d → Orbit d),
    (∀ F, F ∈ S ↔ D.orbit q F) ∧ E ∈ S ∧ f E = E ∧
    (∀ F ∈ S, f F ∈ S ∧ ∃ n : ℕ, f^[n] F = E) ∧
    c = ∑ F ∈ S.erase E, D.arc q F (f F)}
def u (q : ℝ) (E : Orbit d) : ℝ :=
  D.tree q E - sInf {t | ∃ F, D.orbit q F ∧ t = D.tree q F}
def rate (q : ℝ) (y : V d) : ℝ :=
  sInf {t | ∃ E, D.orbit q E ∧ t = D.u q E + D.between q E {y}}
def minimizing (q : ℝ) (E : Orbit d) : Prop := D.orbit q E ∧ D.u q E = 0
def minLosses (q : ℝ) : Set ℝ :=
  {v | ∃ E, D.minimizing q E ∧ v = D.orbitLoss q E}
def sole (q : ℝ) (p : V d) : Prop :=
  ∀ E, D.orbit q E → E ≠ {p} → D.tree q {p} < D.tree q E
def beaten (q : ℝ) (p : V d) : Prop :=
  ∃ E, D.orbit q E ∧ E ≠ {p} ∧ D.tree q E < D.tree q {p}
def tied (q : ℝ) (p : V d) : Prop :=
  D.minimizing q {p} ∧ ∃ E, D.minimizing q E ∧ E ≠ {p}
end Arm
def siteAnswer (D : Arm d) (q : ℝ) (xs : List (QVec d)) : Prop :=
  xs.Nodup ∧ ∀ x, D.chain q x ↔ ∃ y ∈ xs, x = realVec y
abbrev SiteRecord (d : ℕ) := QVec d × ℕ × QVec d × QVec d × ℚ
def recordCode (r : SiteRecord d) : VecCode × ℕ × VecCode × VecCode × QCode :=
  (vecCode r.1, r.2.1, vecCode r.2.2.1, vecCode r.2.2.2.1, nameQ r.2.2.2.2)
def exactList (D : Arm d) (I : Segment) (c : Program) : Prop :=
  ∀ q : ℚ, (q : ℝ) ∈ I.closed → ∃ rs : List (SiteRecord d),
    Prints c (nameQ q) (rs.map recordCode) ∧ siteAnswer D q (rs.map Prod.fst) ∧
    ∀ r ∈ rs, let x := realVec r.1
      D.period q x r.2.1 ∧
      (∀ i, z q x i true = r.2.2.1 i ∧ z q x i false = r.2.2.2.1 i) ∧
      D.priorityReward q x = r.2.2.2.2
def effectiveField (input : ℕ) (R : Set ℝ) (f : ℝ → V d → ℝ)
    (approx modulus : Program) : Prop :=
  (∀ (q : ℚ) (x : QVec d) (ε : ℚ), (q : ℝ) ∈ R → simplex (realVec x) → 0 < ε →
    ∃ v : ℚ, Prints approx (input, nameQ q, vecCode x, nameQ ε) (nameQ v) ∧
      |(v : ℝ) - f q (realVec x)| ≤ ε) ∧
  ∀ ε : ℚ, 0 < ε → ∃ δ : ℚ, 0 < δ ∧ Prints modulus (input, nameQ ε) (nameQ δ) ∧
    ∀ q ∈ R, ∀ q' ∈ R, ∀ x y, simplex x → simplex y →
      |q-q'| + tv x y < δ → |f q x - f q' y| ≤ ε
def effectiveScalar (I : Segment) (f : ℝ → ℝ) : Prop :=
  ∃ approx modulus : Program,
    (∀ q ε : ℚ, (q : ℝ) ∈ I.closed → 0 < ε →
      ∃ v : ℚ, Prints approx (nameQ q, nameQ ε) (nameQ v) ∧ |(v : ℝ) - f q| ≤ ε) ∧
    ∀ ε : ℚ, 0 < ε → ∃ δ : ℚ, 0 < δ ∧ Prints modulus (nameQ ε) (nameQ δ) ∧
      ∀ q ∈ I.closed, ∀ q' ∈ I.closed, |q-q'| < δ → |f q - f q'| ≤ ε
def rateInput (A : RationalArm d) (R : Domain d) : ℕ := Nat.pair A.code R.code
def gridError (D : Arm d) (q : ℝ) (b : Budget) (ι : Initial d b) (m : Counts d) : ℝ :=
  |-(Real.log (D.atom b ι m)) / b.N - D.rate q (proportions b m)|
def rateGuarantee (D : Arm d) (S : Set ℝ) (ε : ℚ) (N₀ : ℕ) (δ : ℚ) : Prop :=
  0 < δ ∧ ∀ q ∈ S, ∀ b : Budget, N₀ ≤ b.N → |b.alpha - q| < δ →
    ∀ (ι : Initial d b) (m : Counts d), ValidCounts b m →
      0 < D.atom b ι m ∧ gridError D q b ι m ≤ ε
def rateCertificate (input : ℕ) (D : Arm d) (S : Set ℝ) (bound : Program) : Prop :=
  ∀ ε : ℚ, 0 < ε → ∃ (N₀ : ℕ) (δ : ℚ),
    Prints bound (input, nameQ ε) (N₀, nameQ δ) ∧ rateGuarantee D S ε N₀ δ
abbrev SinglePast (d : ℕ) := List (State d × Bool)
abbrev SinglePolicy (d : ℕ) := SinglePast d → State d → PMF Bool
def Arm.singleSum (D : Arm d) (ν : ℝ) (σ : SinglePolicy d) :
    ℕ → SinglePast d → State d → ℝ
  | 0, _, _ => 0
  | n+1, h, i => ∑ a, (σ h i a).toReal *
      (D.r a i - ν * bit a + ∑ j, D.P a i j * D.singleSum ν σ n ((i,a)::h) j)
def Arm.singleAverage (D : Arm d) (ν : ℝ) (σ : SinglePolicy d)
    (ι : PMF (State d)) (n : ℕ) : ℝ :=
  (∑ i, (ι i).toReal * D.singleSum ν σ n [] i) / n
def Arm.singleOpt (D : Arm d) (ν : ℝ) (ι : PMF (State d)) : ℝ :=
  ⨆ σ, limsup (D.singleAverage ν σ ι) atTop
def piecewiseQA (f : ℝ → ℝ) : Prop :=
  ContinuousOn f (Set.Ioo 0 1) ∧
  ∃ pieces : List (Segment × ℚ × ℚ),
    (∀ q ∈ Set.Ioo (0 : ℝ) 1, ∃ t ∈ pieces, q ∈ t.1.closed) ∧
    ∀ t ∈ pieces, ∀ q ∈ Set.Ioo (0 : ℝ) 1, q ∈ t.1.closed →
      f q = (t.2.1 : ℝ) + q * t.2.2
def optimum (D : Arm d) (q : ℝ) (w : Occupation d) : Prop :=
  D.feasibleLP q w ∧ D.payoffLP w = D.relaxed q
abbrev QCov := Fin 2 → Fin 2 → ℚ
structure Construction (d : ℕ) where
  arm : RationalArm d
  J : Segment
  I : Segment
  πQ : QVec d
  center : QVec d
  radius : ℚ
  triggerRadius : ℚ
  D₀ : State d
  C₁ : State d
  C₂ : State d
  low : State d
  L : ℕ
  land : ℕ
  covariance : QCov
def swapRank (i j : State d) (k : State d) : ℕ := (Equiv.swap i j k).val
def ball (x : V d) (r : ℝ) : Set (V d) :=
  {y | simplex y ∧ tv y x ≤ r}
def intervention (x : Pop d b) (a : Move b) : Prop :=
  activeCounts x a ≠ wCounts b (counts x)
def dates (h : Past d b) : ℕ :=
  (h.filter fun xa => decide (intervention xa.1 xa.2)).length
def follows (σ : Policy d b) : Past d b → Prop
  | [] => True
  | (x,a)::h => follows σ h ∧ a ∈ (σ h x).support
def Arm.frequencyAverage (D : Arm d) (σ : Policy d b) (ι : Initial d b) (T : ℕ) : ℝ :=
  (∑ t ∈ Finset.range T, D.expect σ ι t fun h x =>
    ∑ a, if intervention x a then (σ h x a).toReal else 0) / T
def Arm.frequency (D : Arm d) (σ : Policy d b) (ι : Initial d b) : ℝ :=
  limsup (D.frequencyAverage σ ι) atTop
def Arm.frontier (D : Arm d) (b : Budget) (ι : Initial d b) (δ : ℝ) : ℝ :=
  sSup {u | ∃ σ : Policy d b, D.frequency σ ι ≤ δ ∧ u = D.upper σ ι - D.wValue b ι}
def Arm.waitTo (D : Arm d) (b : Budget) (S : Set (V d)) : ℕ → Counts d → ℝ
  | 0, _ => 0
  | n+1, m =>
    if proportions b m ∈ S then 0 else
      1 + ∑ y : Draws m (wCounts b m), D.drawWeight y * D.waitTo b S n (destinations y)
def Arm.meanHit (D : Arm d) (b : Budget) (S : Set (V d)) (m : Counts d) : ℝ :=
  ⨆ n : ℕ, D.waitTo b S n m
def Arm.hitFinite (D : Arm d) (b : Budget) (S : Set (V d)) : Prop :=
  (∃ m, ValidCounts b m ∧ proportions b m ∈ S) ∧
  ∃ M : ℝ, ∀ m, ValidCounts b m → ∀ n, D.waitTo b S n m ≤ M
abbrev Bias (d : ℕ) := Counts d → ℝ
def Arm.pushBias (D : Arm d) (h : Bias d) (x a : Counts d) : ℝ :=
  ∑ y : Draws x a, D.drawWeight y * h (destinations y)
def Arm.countCost (D : Arm d) (b : Budget) (x a : Counts d) : ℝ :=
  (∑ i, ∑ u, (groupSize x a i u : ℝ) * D.slack 0 i u) / b.N
def biasValues (b : Budget) (h : Bias d) : Set ℝ :=
  {v | ∃ x, ValidCounts b x ∧ h x = v}
def span (b : Budget) (h : Bias d) : ℝ :=
  sSup (biasValues b h) - sInf (biasValues b h)
def acc (u : ℕ → ℝ) : Set ℝ :=
  {x | ∃ k : ℕ → ℕ, StrictMono k ∧ Tendsto (u ∘ k) atTop (𝓝 x)}
def unitSequence (a : ℕ → ℚ) : Prop := ∀ n, a n ∈ Set.Icc (0 : ℚ) 1
def computes (c : Program) (a : ℕ → ℚ) : Prop := ∀ n, Prints c n (nameQ (a n))
def targetInterval (a : ℕ → ℚ) : Set ℝ :=
  let u := fun n => (a n : ℝ)
  Set.Icc (liminf u atTop) (limsup u atTop)
abbrev IntervalCompiler := Program → QCode × QCode
abbrev RuleCode := QCode × ℕ → ℕ
abbrev Schedule := ℚ → Sizes
def byRule (K : RuleCode) : Schedule := fun q n => budget n (K (nameQ q, n))
def admissible (I : Segment) (K : RuleCode) : Prop :=
  Computable K ∧ ∀ q : ℚ, (q : ℝ) ∈ I.closed →
    full (byRule K q) ∧ along (byRule K q) q
def pi03 {α : Type} [Primcodable α] (p : α → Prop) : Prop :=
  ∃ D : α × ℕ × ℕ × ℕ → Prop, ComputablePred D ∧
    ∀ x, p x ↔ ∀ i, ∃ j, ∀ k, D (x,i,j,k)
def hardOn {α : Type} [Primcodable α] (valid yes : α → Prop) : Prop :=
  ∀ p : ℕ → Prop, pi03 p →
    ∃ f : ℕ → α, Computable f ∧ ∀ e, valid (f e) ∧ (p e ↔ yes (f e))
def completeOn (I : Segment) (yes : QCode → Prop) : Prop :=
  pi03 (fun x => I.valid x ∧ yes x) ∧ hardOn I.valid yes
def promisedComplete {α : Type} [Primcodable α] (valid yes : α → Prop) : Prop :=
  (∃ p : α → Prop, pi03 p ∧ ∀ x, valid x → (p x ↔ yes x)) ∧ hardOn valid yes
def noRecognizer {α : Type} [Primcodable α] (valid zero one : α → Prop) : Prop :=
  (¬ ∃ r : α → Prop, REPred r ∧ ∀ x, valid x → (zero x ∨ one x) → (r x ↔ zero x)) ∧
  (¬ ∃ r : α → Prop, REPred r ∧ ∀ x, valid x → (zero x ∨ one x) → (r x ↔ one x))
def Arm.byTime (D : Arm d) (b : Budget) (y : Counts d) : ℕ → Counts d → ℝ
  | 0, _ => 0
  | n+1, x =>
    ∑ w : Draws x (wCounts b x), D.drawWeight w *
      if destinations w = y then 1 else D.byTime b y n (destinations w)
def stepEstimates (D : Arm d) (C : ℚ) : Prop :=
  0 < C ∧
  (∀ q ∈ Set.Ioo (0 : ℝ) 1, ∀ x y, simplex x → simplex y →
    2 * tv y (D.fluid q x) ^ 2 ≤ D.oneCost q x y ∧ D.oneCost q x (D.fluid q x) = 0 ∧
    ∀ q' ∈ Set.Ioo (0 : ℝ) 1, ∀ x' y', simplex x' → simplex y' →
      |D.oneCost q x y - D.oneCost q' x' y'| ≤
        (C : ℝ) * Real.sqrt (|q-q'| + tv x x' + tv y y')) ∧
  ∀ b : Budget, ∀ x y, ValidCounts b x → ValidCounts b y →
    let p := D.countStep x (wCounts b x) y
    0 < p ∧ |-(Real.log p) / b.N - D.oneCost b.alpha (proportions b x) (proportions b y)| ≤
      (C : ℝ) * Real.log (b.N + 1) / b.N
def effectivePassage (input : ℕ) (S : Set ℝ) (D : Arm d) (approx modulus : Program) : Prop :=
  (∀ (q : ℚ) (x y : QVec d) (η : ℚ), (q : ℝ) ∈ S →
    simplex (realVec x) → simplex (realVec y) → 0 < η →
    ∃ v : ℚ, Prints approx (input, nameQ q, vecCode x, vecCode y, nameQ η) (nameQ v) ∧
      |(v : ℝ) - D.passage q (realVec x) (realVec y)| ≤ η) ∧
  ∀ η : ℚ, 0 < η → ∃ δ : ℚ, 0 < δ ∧ Prints modulus (input, nameQ η) (nameQ δ) ∧
    ∀ q ∈ S, ∀ q' ∈ S, ∀ x y x' y', simplex x → simplex y → simplex x' → simplex y' →
      |q-q'| + tv x x' + tv y y' < δ → |D.passage q x y - D.passage q' x' y'| ≤ η
def passageBound (D : Arm d) (S : Set ℝ) (η : ℚ) (n₀ N₀ : ℕ) (γ δ : ℚ) : Prop :=
  0 < γ ∧ 0 < δ ∧ ∀ q ∈ S, ∀ b : Budget, N₀ ≤ b.N →
    (|b.alpha-q| < δ → ∀ x y, ValidCounts b x → ValidCounts b y →
      let H := ⌊Real.exp ((γ : ℝ) * b.N)⌋₊
      let cost := D.passage q (proportions b x) (proportions b y)
      Real.exp (-(b.N : ℝ)*(cost+η)) ≤ D.byTime b y n₀ x ∧
      D.byTime b y n₀ x ≤ D.byTime b y H x ∧
      D.byTime b y H x ≤ Real.exp (-(b.N : ℝ)*(cost-η))) ∧
    ∀ E, D.orbit q E → ∀ z ∈ E, ∀ y, ValidCounts b y →
      tv (proportions b y) z ≤ d / (b.N : ℝ) →
      ∀ x, simplex x → |D.passage q x (proportions b y) - D.between q {x} E| ≤ η
def boundaryLimit : ℝ := 1 / Real.sqrt 2
def boundary (e : ℕ) : ℝ := boundaryLimit - 1 / (2 : ℝ)^(e+4)
def boundaries : Set ℝ := insert boundaryLimit (Set.range boundary)
def programAt (x : ℝ) : ℕ :=
  let S : Set ℕ := {e | 1 ≤ e ∧ boundary (e-1) < x ∧ x < boundary e}
  if S.Nonempty then sInf S else 0
def stage (N : ℕ) : ℕ := ⌊Real.sqrt (Real.logb 2 (Real.logb 2 N))⌋₊
def ranked (r : State d → ℕ) (q : ℝ) (x : V d) (i : State d) : ℝ :=
  min (x i) (max (q - ∑ k ∈ Finset.univ.filter (fun k => r k < r i), x k) 0)
def Arm.rankedMean (D : Arm d) (r : State d → ℕ) (q : ℝ) (x : V d) : V d :=
  ∑ i, ((x i - ranked r q x i) • D.row i false + ranked r q x i • D.row i true)
namespace Construction
variable (C : Construction d)
abbrev D := C.arm.real
def π := realVec C.πQ
def sigma : Mat 2 := Matrix.of fun i j => (C.covariance i j : ℝ)
def ξ (q : ℝ) : ℝ :=
  3/5 + (q - C.J.left) / (5 * ((C.J.right : ℝ) - C.J.left))
def quotaAt (x : ℝ) : ℝ :=
  C.J.left + 5 * (x - 3/5) * ((C.J.right : ℝ) - C.J.left)
def Vstar : ℝ := C.D.relaxed C.J.left
def cycleCost : ℝ := 1 + 1/(C.L : ℝ)
def A₀ : Set (V d) := ball C.π C.radius
def trigger : Set (V d) := ball (realVec C.center) C.triggerRadius
def phase (q : ℝ) : V d :=
  (C.D.fluid q)^[C.land*C.L] (realVec C.center)
def H (q : ℝ) : Orbit d := C.D.sites q (C.phase q) C.L
def A₁ (q : ℝ) : Set (V d) :=
  {x | ∃ y ∈ C.H q, x ∈ ball y C.radius}
def permanentRank := swapRank C.C₂ C.low
def pulseRank := swapRank C.D₀ C.C₁
def permanent (b : Budget) (ι : Initial d b) : ℝ := C.D.orderValue C.permanentRank b ι
def code : ℕ :=
  encode (C.arm.code, C.J.code, C.I.code, vecCode C.πQ, vecCode C.center,
    nameQ C.radius, nameQ C.triggerRadius, C.D₀.val, C.C₁.val, C.C₂.val,
    C.low.val, C.L, C.land, List.ofFn fun i => vecCode (C.covariance i))
def adjacent : Prop :=
  C.C₁.val = C.D₀.val + 1 ∧ C.C₂.val = C.C₁.val + 1 ∧ C.low.val = C.C₂.val + 1
def a : ℝ := ∑ i ∈ Finset.Iic C.D₀, C.π i
def cheapest : ℝ := C.D.slack 0 C.C₁ true
def capRate (q : ℝ) : ℝ :=
  q * Real.log (q/C.a) + (1-q) * Real.log ((1-q)/(1-C.a))
def B₀ (q : ℝ) : ℝ := C.D.between q {C.π} (C.H q)
def B₁ (q : ℝ) : ℝ := C.D.between q (C.H q) {C.π}
def T₀ (b : Budget) : ℝ :=
  sSup {t | ∃ m, ValidCounts b m ∧ t = C.D.meanHit b C.A₀ m}
def scale (b : Budget) (ι : Initial d b) : ℝ :=
  (C.cycleCost - (C.Vstar - C.D.wValue b ι)) * C.T₀ b
def target (b : Budget) (ι : Initial d b) (δ : ℝ) : ℝ :=
  min (C.D.gap b ι) (δ * C.scale b ι)
def onTrigger (x : Pop d b) : Prop := proportions b (counts x) ∈ C.trigger
def triggered : Policy d b := fun _ x =>
  if C.onTrigger x then PMF.pure (topK C.pulseRank x) else PMF.pure (topK Fin.val x)
def limited (δ : ℝ) : Policy d b := fun h x =>
  if C.onTrigger x ∧ dates h + 1 ≤ ⌊((h.length : ℝ) + 1) * δ⌋₊
  then PMF.pure (topK C.pulseRank x) else PMF.pure (topK Fin.val x)
def VB (b : Budget) (ι : Initial d b) : ℝ := C.D.upper C.triggered ι
def dB (b : Budget) (ι : Initial d b) : ℝ := C.D.frequency C.triggered ι
def shortage (b : Budget) : ℝ :=
  (∑ j ∈ Finset.range (b.N+1), ((b.K-j : ℕ) : ℝ) *
    b.N.choose j * C.a^j * (1-C.a)^(b.N-j)) / b.N
def capScale (b : Budget) : ℝ :=
  Real.exp (-(b.N : ℝ)*C.capRate b.alpha) / (b.N * Real.sqrt b.N)
def advantage (ι : Initial d b) (h : Bias d) (x a : Counts d) : ℝ :=
  h x - C.D.pushBias h x a + (C.Vstar - C.D.wValue b ι) - C.D.countCost b x a
def poisson (ι : Initial d b) (h : Bias d) : Prop :=
  let S := {v | ∃ x, ValidCounts b x ∧ proportions b x ∈ C.A₀ ∧ h x = v}
  (∀ x, ¬ValidCounts b x → h x = 0) ∧
  (∀ x, ValidCounts b x → C.advantage ι h x (wCounts b x) = 0) ∧
  (S.Nonempty → IsLeast S 0) ∧ (¬S.Nonempty → IsLeast (biasValues b h) 0)
def advantageAverage (ι : Initial d b) (h : Bias d) (σ : Policy d b) (T : ℕ) : ℝ :=
  (∑ t ∈ Finset.range T, C.D.expect σ ι t fun past x =>
    ∑ a, (σ past x a).toReal * C.advantage ι h (counts x) (activeCounts x a)) / T
def spectrumAt (ι : Starts d) (q : ℚ) : Set ℝ := acc (gapSeq C.D ι (multiples q))
def tendsGap (ι : Starts d) (B : Schedule) (v : ℝ) (x : QCode) : Prop :=
  Tendsto (gapSeq C.D ι (B (readQ x))) atTop (𝓝 v)
def convergesW (ι : Starts d) (B : Schedule) (x : QCode) : Prop :=
  ∃ v : ℝ, Tendsto (rewardSeq C.D ι (B (readQ x))) atTop (𝓝 v)
abbrev Advice := List VecCode × Program × Program × Program
abbrev Supplemented := QCode × Advice
def certified (z : Supplemented) : Prop :=
  let q := readQ z.1
  let input := rateInput C.arm (.point q)
  C.I.valid z.1 ∧
  (∃ xs : List (QVec d), xs.map vecCode = z.2.1 ∧ siteAnswer C.D q xs) ∧
  effectiveField input {(q : ℝ)} C.D.rate z.2.2.1 z.2.2.2.1 ∧
  rateCertificate input C.D {(q : ℝ)} z.2.2.2.2
open ProbabilityTheory MeasureTheory
def selectProb (u : ℝ) : ℝ :=
  (multivariateGaussian 0 C.sigma).real {w : V 2 | (1-u)*|w 0| < u*|w 1|}
def profile (u : ℝ) : ℝ :=
  ((C.L : ℝ)+1) * C.selectProb u / (1 + C.L * C.selectProb u)
def predicted (b : Budget) : ℝ :=
  C.profile (Tape.h (programAt (C.ξ b.alpha)) (stage b.N))
def regularQuotas : Set ℝ := C.J.closed \ (C.ξ ⁻¹' boundaries)
end Construction
namespace Candidate
open Competing.Construction
def performance (C : Construction d) : Prop :=
  ∀ b : Budget, b.alpha ∈ C.J.closed → ∀ ι : Initial d b,
    (∃! h, C.poisson ι h) ∧
    ∀ h, C.poisson ι h → ∀ σ,
      C.D.upper σ ι - C.D.wValue b ι = limsup (C.advantageAverage ι h σ) atTop
def biasEnds (C : Construction d) : Prop :=
  ∀ ε : ℝ, 0 < ε → uniformLarge C.J.closed fun b =>
    (∃ m, ValidCounts b m ∧ proportions b m ∈ C.A₁ b.alpha) ∧
    ∀ (ι : Initial d b) h, C.poisson ι h →
      relative ε (span b h) (C.scale b ι) ∧ ∀ x, ValidCounts b x →
        (proportions b x ∈ C.A₀ → |h x| ≤ ε * C.T₀ b) ∧
        (proportions b x ∈ C.A₁ b.alpha →
          relative ε (C.D.meanHit b C.A₀ x) (C.T₀ b) ∧
          |h x - C.scale b ι| ≤ ε * C.T₀ b)
def dropOnTrigger (C : Construction d) : Prop :=
  ∀ ε : ℝ, 0 < ε → uniformLarge C.J.closed fun b =>
    ∀ (ι : Initial d b) h, C.poisson ι h → ∀ x, ValidCounts b x →
      proportions b x ∈ C.trigger →
      relative ε (C.advantage ι h x (byRank b C.pulseRank x)) (C.scale b ι)
def slopeAtZero (C : Construction d) : Prop :=
  ∀ b : Budget, b.alpha ∈ C.J.closed → ∀ (ι : Initial d b) h, C.poisson ι h →
    ∃ M : ℝ, IsGreatest {v | ∃ x a, Feasible b x a ∧ C.advantage ι h x a = v} M ∧
      Tendsto (fun δ => C.D.frontier b ι δ / δ) (𝓝[>] 0) (𝓝 M)
def recoveryLemmas (C : Construction d) : Prop :=
  performance C ∧ biasEnds C ∧ dropOnTrigger C ∧ slopeAtZero C
def transferData (C : Construction d) : Prop :=
  C.arm.good ∧ C.D.bounded ∧ C.J.nontrivial ∧ 0 < C.L ∧ C.sigma.PosDef ∧
  StrictMonoOn C.ξ C.J.closed ∧ Set.BijOn C.ξ C.J.closed (Set.Icc (3/5) (4/5)) ∧
  ∃ producer : Program, Prints producer (0 : ℕ) C.code
def transferDynamics (C : Construction d) : Prop :=
  (∀ q ∈ C.J.closed,
    (∀ w, optimum C.D q w ↔ w = z q C.π) ∧ C.D.relaxed q = C.Vstar ∧
    (∀ x, C.D.Fixed q x ↔ x = C.π) ∧ (∃! i, splitAt q C.π i) ∧
    (∃ x, C.D.period q x C.L ∧ C.D.sites q x C.L ≠ {C.π} ∧
      C.D.attracting q (C.D.sites q x C.L)) ∧
    C.D.finiteChain q ∧
    (∀ x, C.D.chain q x ↔ simplex x ∧ (C.D.fluid q)^[C.L] x = x) ∧
    C.D.approachesCycle q) ∧
  (∃ (t : ℕ) (r : ℝ), 0 < t ∧ 0 < r ∧
    (∀ q ∈ C.J.closed, ∀ x ∈ ball C.π r, (C.D.fluid q)^[t] x = C.π) ∧
    ∀ b b' : Budget, b.N = b'.N → b.alpha ∈ C.J.closed → b'.alpha ∈ C.J.closed →
      ∀ m, ValidCounts b m → proportions b m ∈ ball C.π r →
        ∀ y, C.D.countStep m (wCounts b m) y = C.D.countStep m (wCounts b' m) y) ∧
  ∃ c : Program, exactList C.D C.J c
def permanentComparison (C : Construction d) (S : Set ℝ) (V₀ c : ℝ) : Prop :=
  C.low.val = C.C₂.val + 1 ∧ 0 < c ∧ ∃ M : ℝ, 0 < M ∧
  uniformLarge S fun b => ∀ ι,
    Real.exp (-M*b.N) ≤ V₀ - C.D.hard b ι ∧
    V₀ - C.D.hard b ι ≤ V₀ - C.permanent b ι ∧
    V₀ - C.permanent b ι ≤ Real.exp (-c*b.N)
def logBounds (C : Construction d) (S : Set ℝ) : Prop :=
  ∃ a : ℝ, 0 < a ∧ uniformLarge S fun b => ∀ ι,
    let w := (Real.log b.N) ^ (-a)
    w ≤ C.D.gap b ι ∧ C.D.gap b ι ≤ 1-w
def transferFormula (C : Construction d) : Prop :=
  ∀ S : Set ℝ, IsCompact S → S ⊆ C.regularQuotas → ∀ ε : ℝ, 0 < ε →
    uniformLarge S fun b => ∀ ι, |C.D.gap b ι - C.predicted b| ≤ ε
def transfer (C : Construction d) : Prop :=
  transferData C ∧ transferDynamics C ∧
  (∃ c, permanentComparison C C.J.closed C.Vstar c) ∧ transferFormula C ∧ logBounds C C.J.closed
def coneLinear (g : V d → ℝ) : Prop :=
  ∃ (k : ℕ) (normal : Fin k → List (V d)) (coef : Fin k → V d),
    (∀ x, ∃ i, ∀ v ∈ normal i, 0 ≤ dot v x) ∧
    ∀ i x, (∀ v ∈ normal i, 0 ≤ dot v x) → g x = dot (coef i) x
def fixedLocalMaps (C : Construction d) {k : ℕ} (L : AffineList d k) : Prop :=
  ∃ (r : ℝ) (U : Fin k → V d → V d) (W : Fin k → V d → Occupation d),
    0 < r ∧
    (∀ j, U j 0 = 0 ∧ W j 0 = 0 ∧
      (∀ i, coneLinear (fun v => U j v i)) ∧
      (∀ i a, coneLinear (fun v => W j v i a))) ∧
    ∀ j, ∀ q ∈ C.I.closed, ∀ v, mass v = 0 → tv v 0 < r →
      simplex (L.site q j + v) ∧
      C.D.fluid q (L.site q j + v) = L.site q (L.perm j) + U j v ∧
      z q (L.site q j + v) = z q (L.site q j) + W j v
def localStructure (C : Construction d) : Prop :=
  C.I.nontrivial ∧ C.I.closed ⊆ C.J.inside ∧ C.quotaAt boundaryLimit ∈ C.I.inside ∧
  ∃ (k : ℕ) (L : AffineList d k), L.complete C.D C.I ∧ fixedLocalMaps C L ∧
    ∃ c : Program, Prints c (C.arm.code, C.J.code, C.L) (C.I.code, L.code)
def rangeMinima (C : Construction d) : Prop :=
  ∀ q ∈ C.I.closed, C.D.finiteChain q ∧ ∃ p E,
    (∀ x, C.D.Fixed q x ↔ x = p) ∧ (∃! i, splitAt q p i) ∧
    C.D.orbit q {p} ∧ C.D.attracting q E ∧ E ≠ {p} ∧ 0 < C.D.orbitLoss q E ∧
    ∀ F, C.D.minimizing q F ↔ F = {p} ∨ F = E
def twoMinima (C : Construction d) : Prop :=
  ∀ q ∈ C.I.closed, C.D.finiteChain q ∧
    (∀ p, C.D.Fixed q p ↔ p = C.π) ∧ (∃! i, splitAt q C.π i) ∧
    C.D.orbit q {C.π} ∧ C.D.attracting q (C.H q) ∧ C.H q ≠ {C.π} ∧
    0 < C.D.orbitLoss q (C.H q) ∧
    ∀ E, C.D.minimizing q E ↔ E = {C.π} ∨ E = C.H q
def intervalAtEach (C : Construction d) : Prop :=
  ∀ ι : Starts d, ∀ q : ℚ, (q : ℝ) ∈ C.I.closed →
    (∃ a b : ℝ, 0 ≤ a ∧ a ≤ b ∧ b ≤ 1 ∧ C.spectrumAt ι q = Set.Icc a b) ∧
    ∀ B, full B → along B q → acc (gapSeq C.D ι B) = C.spectrumAt ι q
def exactlyIntervals (C : Construction d) : Prop :=
  ∀ ι : Starts d, ∀ S : Set ℝ,
    (∃ q : ℚ, (q : ℝ) ∈ C.I.closed ∧ C.spectrumAt ι q = S) ↔
    (∃ a : ℕ → ℚ, unitSequence a ∧ Computable (nameQ ∘ a) ∧ targetInterval a = S)
def effectiveIntervals (C : Construction d) : Prop :=
  ∃ make : IntervalCompiler, Computable make ∧
    ∀ (p : Program) (a : ℕ → ℚ), computes p a → unitSequence a →
      ∃ I : Segment, I.nontrivial ∧ I.closed ⊆ C.I.closed ∧ make p = I.code ∧
        ∀ B : Sizes, full B → (∀ᶠ n in atTop, (B n).alpha ∈ I.closed) →
          ∀ ι : Starts d, acc (gapSeq C.D ι B) = targetInterval a
def permanentRecovery (C : Construction d) : Prop :=
  let V₀ := C.D.relaxed C.I.left
  (∀ q ∈ C.I.closed, C.D.relaxed q = V₀) ∧ logBounds C C.I.closed ∧
  ∃ c : ℝ, permanentComparison C C.I.closed V₀ c ∧
    uniformLarge C.I.closed fun b => ∀ ι,
      let missed := 1 - (C.permanent b ι - C.D.wValue b ι) / C.D.gap b ι
      0 < C.D.gap b ι ∧ 0 ≤ missed ∧ missed ≤ Real.exp (-c*b.N/2)
def spectrum (C : Construction d) : Prop :=
  C.arm.good ∧ C.D.bounded ∧ C.I.nontrivial ∧ rangeMinima C ∧ intervalAtEach C ∧
  exactlyIntervals C ∧ effectiveIntervals C ∧ permanentRecovery C
def bothProblems (C : Construction d) (ι : Starts d) (B : Schedule) : Prop :=
  completeOn C.I (C.tendsGap ι B 0) ∧ completeOn C.I (C.convergesW ι B)
def decisions (C : Construction d) : Prop :=
  ∀ ι : Starts d,
    bothProblems C ι multiples ∧
    (∀ K : RuleCode, admissible C.I K → bothProblems C ι (byRule K)) ∧
    noRecognizer C.I.valid (C.tendsGap ι multiples 0) (C.tendsGap ι multiples 1)
def bothSupplemented (C : Construction d) (ι : Starts d) (B : Schedule) : Prop :=
  promisedComplete C.certified (fun z => C.tendsGap ι B 0 z.1) ∧
  promisedComplete C.certified (fun z => C.convergesW ι B z.1)
def supplemented (C : Construction d) : Prop :=
  (∃ give : QCode → Advice, Computable give ∧ ∀ x, C.I.valid x → C.certified (x, give x)) ∧
  ∀ ι : Starts d,
    bothSupplemented C ι multiples ∧
    (∀ K, admissible C.I K → bothSupplemented C ι (byRule K)) ∧
    noRecognizer C.certified (fun z => C.tendsGap ι multiples 0 z.1)
      (fun z => C.tendsGap ι multiples 1 z.1)
def profileLaw (C : Construction d) : Prop :=
  let U : Segment := ⟨0,1⟩
  StrictMonoOn C.profile U.closed ∧ Set.BijOn C.profile U.closed U.closed ∧
  ContinuousOn C.profile U.closed ∧ effectiveScalar U C.profile ∧
  effectiveScalar U (Function.invFunOn C.profile U.closed)
def commonReduction (C : Construction d) : Prop :=
  ∀ p : ℕ → Prop, pi03 p → ∃ f : ℕ → QCode, Computable f ∧
    ∀ e, C.I.valid (f e) ∧
      ∀ B : Sizes, (B = multiples (readQ (f e)) ∨ full B) →
        along B (readQ (f e)) → ∀ ι : Starts d,
          let G := gapSeq C.D ι B
          (p e ↔ Tendsto G atTop (𝓝 0)) ∧
          (p e ↔ ∃ v : ℝ, Tendsto (rewardSeq C.D ι B) atTop (𝓝 v)) ∧
          (¬p e → liminf G atTop = 0 ∧ 0 < limsup G atTop)
def prices (C : Construction d) : Prop :=
  C.adjacent ∧ C.D.index C.D₀ = 0 ∧ C.D.Bellman 0 (C.D.gh 0) ∧
  (C.D.gh 0).1 = C.Vstar ∧ C.a < 1 ∧
  0 < C.cheapest ∧ (∀ j, C.D₀ < j → C.cheapest ≤ C.D.slack 0 j true) ∧
  ∀ q ∈ C.J.closed, q < C.a ∧ splitAt q C.π C.D₀ ∧
    C.D.supporting q 0 ∧ C.D.orbitLoss q (C.H q) = C.cycleCost
def regions (C : Construction d) : Prop :=
  0 < C.radius ∧ 0 < C.land ∧ simplex C.π ∧
  (∀ q ∈ C.J.closed,
    C.D.period q (C.phase q) C.L ∧ C.H q ≠ {C.π} ∧ C.D.attracting q (C.H q) ∧
    (∀ y ∈ C.H q, Disjoint C.A₀ (ball y C.radius)) ∧
    (∀ y ∈ C.H q, ∀ y' ∈ C.H q, y ≠ y' → Disjoint (ball y C.radius) (ball y' C.radius)) ∧
    (∀ x ∈ C.A₀, C.D.fluid q x ∈ C.A₀ ∧ splitAt q x C.D₀ ∧
      (C.D.fluid q)^[C.land*C.L] x = C.π ∧
      ∀ i a, 0 < z q x i a → C.D.slack 0 i a = 0) ∧
    (∀ y ∈ C.H q, ∀ x ∈ ball y C.radius, (C.D.fluid q)^[C.land*C.L] x = y)) ∧
  ∀ b b' : Budget, b.N = b'.N → b.alpha ∈ C.J.closed → b'.alpha ∈ C.J.closed →
    ∀ m, ValidCounts b m → proportions b m ∈ C.A₀ →
      ∀ y, C.D.countStep m (wCounts b m) y = C.D.countStep m (wCounts b' m) y
def pulse (C : Construction d) : Prop :=
  simplex (realVec C.center) ∧ 0 < C.triggerRadius ∧
  ∃ (jstar : ℕ) (η : ℝ), 0 < jstar ∧ 0 < η ∧ ∀ q ∈ C.J.closed,
    C.trigger ⊆ C.A₁ q ∧
    (∃ y ∈ C.H q, tv y (realVec C.center) + η ≤ C.triggerRadius) ∧
    ∀ x ∈ C.trigger,
      let first := C.D.rankedMean C.pulseRank q x
      (∃ i, η ≤ |ranked C.pulseRank q x i - Arm.allocation q x i|) ∧
      tv ((C.D.fluid q)^[jstar-1] first) C.π + η ≤ C.radius ∧
      ∀ k < jstar, (C.triggerRadius : ℝ) + η ≤ tv ((C.D.fluid q)^[k] first) (realVec C.center)
def triggerDates (C : Construction d) : Prop :=
  ∀ b : Budget, b.alpha ∈ C.J.closed →
    (∀ (x : Pop d b) (a : Move b), a ∈ (C.triggered [] x).support →
      (intervention x a ↔ C.onTrigger x)) ∧
    ∀ ι : Initial d b,
      Tendsto (C.D.cesaro C.triggered ι) atTop (𝓝 (C.VB b ι)) ∧
      Tendsto (C.D.frequencyAverage C.triggered ι) atTop (𝓝 (C.dB b ι)) ∧
      ∀ ι', C.VB b ι = C.VB b ι' ∧ C.dB b ι = C.dB b ι'
def returnGrowth (C : Construction d) : Prop :=
  ∃ c M : ℝ, 0 < c ∧ 0 < M ∧ uniformLarge C.J.closed fun b =>
    C.D.hitFinite b C.A₀ ∧ Real.exp (c*b.N) ≤ C.T₀ b ∧ C.T₀ b ≤ Real.exp (M*b.N) ∧
    ∀ ι, 0 < C.scale b ι
def frontierLaw (C : Construction d) : Prop :=
  ∀ ε : ℝ, 0 < ε → uniformLarge C.J.closed fun b =>
    ∀ ι, ∀ δ ∈ Set.Icc (0 : ℝ) 1,
      relative ε (C.D.frontier b ι δ) (C.target b ι δ)
def endpoints (C : Construction d) : Prop :=
  ∀ b : Budget, b.alpha ∈ C.J.closed → ∀ ι,
    C.D.frontier b ι 0 = 0 ∧ C.D.frontier b ι 1 = C.D.gap b ι
def triggerLaw (C : Construction d) : Prop :=
  (∃ c : ℝ, 0 < c ∧ uniformLarge C.J.closed fun b =>
    ∀ ι, C.Vstar - C.VB b ι ≤ Real.exp (-c*b.N)) ∧
  ∀ ε : ℝ, 0 < ε → uniformLarge C.J.closed fun b =>
    ∀ ι, relative ε (C.dB b ι) (C.D.gap b ι / C.scale b ι)
def prefixLaw (C : Construction d) : Prop :=
  (∀ b : Budget, b.alpha ∈ C.J.closed → ∀ δ ∈ Set.Ioc (0 : ℝ) 1,
    (∀ h : Past d b, follows (C.limited δ) h → dates h ≤ ⌊(h.length : ℝ) * δ⌋₊) ∧
    ∀ ι : Initial d b, C.D.frequency (C.limited δ) ι ≤ δ) ∧
  ∀ ε : ℝ, 0 < ε → uniformLarge C.J.closed fun b =>
    ∀ ι, ∀ δ ∈ Set.Ioc (0 : ℝ) 1,
      relative ε (C.D.upper (C.limited δ) ι - C.D.wValue b ι) (C.target b ι δ)
def recovery (C : Construction d) : Prop :=
  prices C ∧ regions C ∧ pulse C ∧ triggerDates C ∧ returnGrowth C ∧
  frontierLaw C ∧ endpoints C ∧ triggerLaw C ∧ prefixLaw C
def hardCost (C : Construction d) : Prop :=
  (∃ c M : ℝ, 0 < c ∧ 0 < M ∧ uniformLarge C.I.closed fun b =>
    ∀ ι, ∀ v ∈ ({C.D.hard b ι, C.permanent b ι, C.VB b ι} : Set ℝ),
      relative (M * Real.exp (-c*b.N)) (C.Vstar-v) (C.cheapest * C.shortage b)) ∧
  ∃ c M : ℝ, 0 < c ∧ 0 < M ∧ uniformLarge C.I.closed fun b =>
    ∀ ι, c * C.capScale b ≤ C.Vstar - C.D.hard b ι ∧
      C.Vstar - C.D.hard b ι ≤ M * C.capScale b
def barrier (C : Construction d) : Prop :=
  (∀ q ∈ C.I.closed, C.B₀ q = C.B₁ q ∧ C.capRate q < C.B₀ q) ∧
  ContinuousOn C.B₀ C.I.closed ∧ effectiveScalar C.I C.B₀ ∧
  ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ q ∈ C.I.closed, ∀ q' ∈ C.I.closed,
    q < q' → c₀ * (q'-q) ≤ C.B₀ q - C.B₀ q'
def exponentLaw (C : Construction d) : Prop :=
  ∃ bound : Program, ∀ ε : ℚ, 0 < ε → ∃ N₀ : ℕ,
    Prints bound (nameQ ε) N₀ ∧
    ∀ b : Budget, N₀ ≤ b.N → b.alpha ∈ C.I.closed →
      0 < C.T₀ b ∧ |Real.log (C.T₀ b) / b.N - C.B₀ b.alpha| ≤ ε ∧
      ∀ ι, 0 < C.dB b ι ∧ |-(Real.log (C.dB b ι)) / b.N - C.B₀ b.alpha| ≤ ε
def frequencyThreshold (C : Construction d) : Prop :=
  ∀ q ∈ C.I.closed, ∀ B, along B q → (∀ᶠ n in atTop, (B n).alpha ∈ C.I.closed) →
    ∀ (ι : Starts d) (a : ℝ), 0 < a →
      let share := fun n => C.D.frontier (B n) (ι (B n)) (Real.exp (-a*(B n).N)) /
        C.D.gap (B n) (ι (B n))
      (a < C.B₀ q → Tendsto share atTop (𝓝 1)) ∧
      (C.B₀ q < a → Tendsto share atTop (𝓝 0))
def constructed (C : Construction d) : Prop :=
  transfer C ∧ localStructure C ∧ spectrum C ∧ twoMinima C
def fixedArm : Prop :=
  ∃ d, ∃ C : Construction d,
    constructed C ∧ decisions C ∧ supplemented C ∧ recovery C ∧
    hardCost C ∧ barrier C ∧ exponentLaw C ∧ frequencyThreshold C ∧
    profileLaw C ∧ commonReduction C ∧ recoveryLemmas C
def lemma3_3 : Prop :=
  ∃ alg : Program, ∀ (d : ℕ) (A : RationalArm d), A.good →
    ∃ C : ℚ, Prints alg A.code (nameQ C) ∧ stepEstimates A.real C
def lemma3_4 : Prop :=
  ∃ approx modulus bound : Program,
    ∀ (d : ℕ) (A : RationalArm d), A.good → ∀ R : Domain d, R.valid A.real →
      let D := A.real
      let input := rateInput A R
      let Δ : Set (V d) := {x | simplex x}
      ContinuousOn (fun p : ℝ × V d × V d => D.passage p.1 p.2.1 p.2.2)
        (R.set ×ˢ (Δ ×ˢ Δ)) ∧
      effectivePassage input R.set D approx modulus ∧
      (∀ η : ℚ, 0 < η → ∃ (n₀ N₀ : ℕ) (γ δ : ℚ),
        Prints bound (input, nameQ η) (n₀, N₀, nameQ γ, nameQ δ) ∧
        passageBound D R.set η n₀ N₀ γ δ) ∧
      ∀ q ∈ R.set, ∀ x, simplex x →
        IsLeast {v | ∃ E, D.orbit q E ∧ v = D.between q {x} E} 0
def proposition3_1 : Prop :=
  (∀ (d : ℕ) (A : RationalArm d), A.good → ∀ q ∈ Set.Ioo (0 : ℝ) 1,
    A.real.finiteChain q → A.real.phaseConclusion q) ∧
  ∃ c : Program, ∀ (d : ℕ) (A : RationalArm d), A.good → ∀ q : ℚ, 0 < q → q < 1 →
    let x := (A.code, nameQ q)
    (Halts c x ↔ A.real.finiteChain q) ∧
    (Halts c x → ∃ xs : List (QVec d),
      Prints c x (xs.map vecCode) ∧ siteAnswer A.real q xs)
def theorem3_6 : Prop :=
  ∃ approx modulus bound : Program, ∀ (d : ℕ) (A : RationalArm d), A.good →
    ∀ R : Domain d, R.valid A.real →
      let D := A.real
      let input := rateInput A R
      ContinuousOn (fun p : ℝ × V d => D.rate p.1 p.2) (R.set ×ˢ {x | simplex x}) ∧
      effectiveField input R.set D.rate approx modulus ∧
      rateCertificate input D R.set bound ∧
      ∀ q ∈ R.set,
        (∀ E, D.orbit q E → ∀ x ∈ E, D.rate q x = D.u q E) ∧
        (∀ y, simplex y → (D.rate q y = 0 ↔ ∃ E, D.minimizing q E ∧ y ∈ E)) ∧
        ∀ B, along B q → ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
          ∀ ι m, ValidCounts (B n) m → gridError D q (B n) ι m ≤ ε
def strictCertificates : Prop :=
  ∃ less more : Program, ∀ (d : ℕ) (A : RationalArm d), A.good →
    ∀ q : ℚ, 0 < q → q < 1 → ∀ p, A.real.Fixed q p →
      (Halts less (A.code, nameQ q) ↔ A.real.finiteChain q ∧ A.real.sole q p) ∧
      (Halts more (A.code, nameQ q) ↔ A.real.finiteChain q ∧ A.real.beaten q p)
def corollary3_7 : Prop :=
  strictCertificates ∧
  ∀ (d : ℕ) (A : RationalArm d), A.good →
    let D := A.real
    ∀ q, inDomain D q → ∀ p, D.Fixed q p → ∀ B, along B q →
    ∀ ι : (n : ℕ) → Initial d (B n),
      let G := fun n => D.gap (B n) (ι n)
      let losses := D.minLosses q
      IsLeast losses (sInf losses) ∧ IsGreatest losses (sSup losses) ∧
      sInf losses ≤ liminf G atTop ∧ liminf G atTop ≤ limsup G atTop ∧
      limsup G atTop ≤ sSup losses ∧
      (D.sole q p → Tendsto G atTop (𝓝 0)) ∧
      (D.beaten q p → 0 < liminf G atTop)
def corollary3_8 : Prop :=
  ∀ (d : ℕ) (A : RationalArm d), A.good →
    let D := A.real
    ∀ q, inDomain D q → ∀ p, D.Fixed q p → (∃ i, splitAt q p i) →
    ∀ B, along B q → ∀ ι : (n : ℕ) → Initial d (B n),
      let G := fun n => D.gap (B n) (ι n)
      (expSmall B G ↔ D.sole q p) ∧
      (D.tied q p →
        expSmall B (fun n => D.lossOpt (B n) (ι n)) ∧
        (∀ᶠ n in atTop, 0 < G n) ∧
        Tendsto (fun n => -Real.log (G n) / (B n).N) atTop (𝓝 0))
def rootComparison : Prop :=
  ∀ (d : ℕ) (D : Arm d), D.Standard →
    ∃ C : ℝ, 0 < C ∧ ∀ (b : Budget) (ι : Initial d b),
      0 ≤ D.lossOpt b ι ∧ D.lossOpt b ι ≤ C / Real.sqrt b.N
def slackCriterion : Prop :=
  ∀ (d : ℕ) (D : Arm d), D.Standard →
    ∀ q ∈ Set.Ioo (0 : ℝ) 1, ∀ ν, D.supporting q ν →
    ∀ B : Sizes, along B q → ∀ ι : (n : ℕ) → Initial d (B n),
      (Tendsto (fun n => D.gap (B n) (ι n)) atTop (𝓝 0) ↔
        ∀ ε : ℝ, 0 < ε →
          Tendsto (fun n => D.μ (B n) (ι n) (fun m => ε < D.badMass (B n) ν m))
            atTop (𝓝 0))
def theorem2_1 : Prop := rootComparison ∧ slackCriterion
def lemma2_2 : Prop :=
  ∃ hardAlg singleAlg : Program, ∀ (d : ℕ) (A : RationalArm d), A.good →
    let D := A.real
    (∀ b : Budget, ∃ (v : ℚ) (f : Pop d b → Move b) (g : Counts d → Counts d),
      Prints hardAlg (A.code, b.N, b.K) (nameQ v) ∧
      (∀ x, activeCounts x (f x) = g (counts x)) ∧
      ∀ ι, D.hard b ι = v ∧
        Tendsto (D.cesaro (fun _ x => PMF.pure (f x)) ι) atTop (𝓝 (v : ℝ))) ∧
    ∀ ν : ℚ, ∃ (v : ℚ) (f : Rule d),
      Prints singleAlg (A.code, nameQ ν) (nameQ v) ∧
      ∀ ι, D.singleOpt ν ι = v ∧
        Tendsto (D.singleAverage ν (fun _ i => PMF.pure (f i)) ι) atTop (𝓝 (v : ℝ))
def lemma2_3 : Prop :=
  ∀ (d : ℕ) (A : RationalArm d), A.good →
    let D := A.real
    ∃ π : ℝ → V d, (∀ i, piecewiseQA (fun q => π q i)) ∧
      (∀ i a, piecewiseQA (fun q => z q (π q) i a)) ∧
      ∀ q ∈ Set.Ioo (0 : ℝ) 1,
        (∀ x, D.Fixed q x ↔ x = π q) ∧
        (∀ w, optimum D q w ↔ w = z q (π q)) ∧
        ({x | ∃ n, D.period q x n}.Finite →
          ∀ E, D.orbit q E → E ≠ {π q} → 0 < D.orbitLoss q E)
def positiveTheory : Prop :=
  theorem2_1 ∧ lemma2_2 ∧ lemma2_3 ∧ proposition3_1 ∧ lemma3_3 ∧ lemma3_4 ∧
  theorem3_6 ∧ corollary3_7 ∧ corollary3_8
def principal : Prop := positiveTheory ∧ fixedArm
end Candidate
end
end Competing
-- UNPROVED challenge placeholders only. The proofs are in Solutions.Joint.
theorem Competing.Solution.proves_principal : Competing.Candidate.principal := by sorry
