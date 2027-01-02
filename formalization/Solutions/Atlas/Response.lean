module
public import Solutions.Atlas.Cones

/-! A sign pattern with a common strict margin, including the zero
branches. A perturbation acts by the same two truncated prefix sums. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
namespace Competing.Atlas
open Candidate
variable {d : ℕ} {q s r a b c : ℝ} {x y v : V d}

def Side (r a b : ℝ) := (a = 0 ∧ b = 0) ∨ (0 < a ∧ 4*r < b) ∨ (a < 0 ∧ b < -(4*r))
def Safe (r q : ℝ) (x : V d) (s : ℝ) (y : V d) :=
  simplex y ∧ ∀ i, 4*r < y i ∧ Side r (q-before x i) (s-before y i) ∧
    Side r (q-through x i) (s-through y i)

def part (a c : ℝ) := if a = 0 then max (-c) 0 else if 0 < a then -c else 0

theorem Side.delta (h : Side r a b) (hr : 0 < r) (hc : |c| < 2*r) :
    max (b-c) 0 = max b 0 + part a c := by
  unfold part
  rcases h with ⟨rfl,rfl⟩|⟨ha,hb⟩|⟨ha,hb⟩
  · simp
  · rw [ite_eq_right ha.ne',ite_eq_left ha,max_eq_left (by linarith [abs_lt.mp hc]),
      max_eq_left (by linarith)]
    ring
  · rw [ite_eq_right ha.ne,ite_eq_right ha.not_gt,max_eq_right (by linarith [abs_lt.mp hc]),
      max_eq_right (by linarith),add_zero]

theorem Side.gap (h : Side r a (q-s)) : s = q ∨ 4*r < |s-q| := by
  rcases h with h|h|h
  · exact Or.inl (by linarith [h.2])
  · exact Or.inr (by linarith [h.2,neg_le_abs (s-q)])
  exact Or.inr (by linarith [h.2,le_abs_self (s-q)])

theorem Safe.margins (h : Safe r q x s y) : Margins s r y :=
  fun i => ⟨Or.inr (h.2 i).1,(h.2 i).2.1.gap,(h.2 i).2.2.gap⟩

theorem Safe.valid (h : Safe r q x s y) (hv : mass v = 0) (ht : tv v 0 < r) :
    simplex (y+v) := by
  constructor
  · intro i
    have hm := (abs_le.mp (tv_coord v 0 i)).1
    simp only [PiLp.zero_apply,sub_zero] at hm
    rw [PiLp.add_apply]
    linarith [(h.2 i).1,tv_nonneg v 0]
  · simpa [mass,sum_add_distrib] using congrArg₂ (· + ·) h.1.2 hv

def take (q : ℝ) (x v : V d) (i : State d) :=
  part (q-before x i) (before v i) - part (q-through x i) (through v i)

def changeZ (q : ℝ) (x v : V d) : Occupation d :=
  fun i a => if a then take q x v i else v i - take q x v i

def changeF (D : Arm d) (q : ℝ) (x v : V d) : V d :=
  vec fun j => ∑ i, ∑ a, changeZ q x v i a * D.P a i j

theorem alloc (hx : simplex x) (q : ℝ) (i : State d) :
    Arm.allocation q x i = max (q-before x i) 0 - max (q-through x i) 0 := by
  rw [through_eq,Arm.allocation,← before]
  simp only [min_def,max_def]; split_ifs <;> linarith [hx.1 i]

theorem Safe.take (h : Safe r q x s y) (hr : 0 < r) (hv : mass v = 0) (ht : tv v 0 < r)
    (i : State d) : Arm.allocation s (y+v) i = Arm.allocation s y i + take q x v i := by
  have hp (S : Finset (State d)) : |∑ j ∈ S, v j| < 2*r := by
    simpa using (tv_partial v 0 S).trans_lt (show 2 * tv v 0 < 2*r by linarith)
  have hb : before (y+v) i = before y i + before v i := by simp [before,sum_add_distrib]
  have hg : through (y+v) i = through y i + through v i := by simp [through,sum_add_distrib]
  rw [alloc (h.valid hv ht),alloc h.1,hb,hg,← sub_sub,← sub_sub s (through y i),
    (h.2 i).2.1.delta (c := before v i) hr (hp (Iio i)),(h.2 i).2.2.delta (c := through v i) hr (hp (Iic i))]
  unfold Atlas.take
  ring

theorem Safe.response (h : Safe r q x s y) (hr : 0 < r) (hv : mass v = 0) (ht : tv v 0 < r) :
    z s (y+v) = z s y + changeZ q x v := by
  funext i a
  cases a <;> simp [z,changeZ,h.take hr hv ht]; ring

theorem Safe.flow (D : Arm d) (h : Safe r q x s y) (hr : 0 < r) (hv : mass v = 0)
    (ht : tv v 0 < r) : D.fluid s (y+v) = D.fluid s y + changeF D q x v := by
  ext j
  simp only [PiLp.add_apply,Arm.fluid_apply,h.response hr hv ht,Pi.add_apply,add_mul,
    sum_add_distrib]
  rfl

theorem cone_part (a : ℝ) {f : V d → ℝ} (h : coneLinear f) :
    coneLinear fun v => part a (f v) := by
  unfold part
  by_cases ha : a = 0
  · simp only [ite_eq_left ha]; exact h.neg.positive
  simp only [ite_eq_right ha]
  by_cases hp : 0 < a
  · simp only [ite_eq_left hp]; exact h.neg
  simp only [ite_eq_right hp]; exact coneLinear.zero

theorem cone_z (q : ℝ) (x : V d) (i : State d) (a : Bool) :
    coneLinear (fun v => changeZ q x v i a) := by
  have hs (S : Finset (State d)) : coneLinear (fun v : V d => ∑ j ∈ S, v j) :=
    coneLinear.sum S (fun j v => v j) coneLinear.coord
  have ht : coneLinear fun v => take q x v i :=
    (cone_part _ (hs (Iio i))).sub (cone_part _ (hs (Iic i)))
  cases a
  · exact (coneLinear.coord i).sub ht
  exact ht

theorem cone_f (D : Arm d) (q : ℝ) (x : V d) (j : State d) :
    coneLinear (fun v => changeF D q x v j) :=
  coneLinear.sum univ (fun i v => ∑ a, changeZ q x v i a * D.P a i j)
    fun i => coneLinear.sum univ (fun a v => changeZ q x v i a * D.P a i j)
      fun a => (cone_z q x i a).mul _

theorem maps {k : ℕ} {C : Construction d} {L : AffineList d k} (hc : L.complete C.D C.I)
    (hr : 0 < r) (h : ∀ s ∈ C.I.closed, ∀ i, Safe r q (L.site q i) s (L.site s i)) :
    fixedLocalMaps C L := by
  refine ⟨r,fun i => changeF C.D q (L.site q i),fun i => changeZ q (L.site q i),
    hr,fun j => ?_,fun j s hs v hv ht => ?_⟩
  · have hz : changeZ q (L.site q j) 0 = 0 := by
      funext i a
      simp [changeZ,take,part,before,through]
    refine ⟨?_,hz,cone_f _ _ _,cone_z _ _⟩
    ext i
    simp [changeF,hz,vec]
  · have hy := h s hs j
    refine ⟨hy.valid hv ht,?_,hy.response hr hv ht⟩
    rw [hy.flow C.D hr hv ht,(hc s hs).2.2]

end Competing.Atlas
