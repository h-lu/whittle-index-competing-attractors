module
public import Solutions.Optimizer.Unique
public import Solutions.Optimizer.Rational

/-! Glue rational line segments on the open quota domain. A segment
may include either boundary quota, without extending any uniqueness claim. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace Competing
variable {d : ℕ} {A : RationalArm d}

theorem piecewise_of_closed_cover {I : Type*} [Finite I] {f : ℝ → ℝ}
    (piece : I → Segment × ℚ × ℚ)
    (cover : ∀ q ∈ Set.Ioo (0:ℝ) 1, ∃ i, q ∈ (piece i).1.closed)
    (eq : ∀ i q, q ∈ Set.Ioo (0:ℝ) 1 → q ∈ (piece i).1.closed →
      f q = ((piece i).2.1 : ℝ) + q * (piece i).2.2) : piecewiseQA f := by
  let J := Set.Ioo (0:ℝ) 1
  let C := fun i => (Subtype.val : J → ℝ) ⁻¹' (piece i).1.closed
  let _ := Fintype.ofFinite I
  refine ⟨?_,univ.toList.map piece,?_,?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    refine (locallyFinite_of_finite C).continuous ?_ (fun _ =>
      isClosed_Icc.preimage continuous_subtype_val) (fun i => ?_)
    · exact Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr (cover _ x.property)
    · have hc : Continuous (fun x : J => ((piece i).2.1 : ℝ) + x.val * (piece i).2.2) :=
        continuous_const.add (continuous_subtype_val.mul continuous_const)
      exact hc.continuousOn.congr fun x hx => eq i x x.property hx
  · intro q hq
    obtain ⟨i,hi⟩ := cover q hq
    exact ⟨piece i,List.mem_map_of_mem (by simp),hi⟩
  · intro p hp
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
    exact eq i

theorem RationalArm.good.pieces (h : A.good) (F : ℝ → ℝ) (r : Rule d → ℚ)
    (hF : ∀ (f g : Rule d) (ν : ℝ), A.real.optimalRule ν f → A.real.optimalRule ν g →
      A.real.usage f < A.real.usage g →
      ∀ q ∈ Set.Ioo (0:ℝ) 1, q ∈ Set.Icc (A.real.usage f) (A.real.usage g) →
        F q = leftWeight (A.real.usage f) (A.real.usage g) q * r f +
              rightWeight (A.real.usage f) (A.real.usage g) q * r g) : piecewiseQA F := by
  let I := {p : Rule d × Rule d // A.real.usage p.1 < A.real.usage p.2 ∧
    ∃ ν, A.real.optimalRule ν p.1 ∧ A.real.optimalRule ν p.2}
  choose u hu using h.rat_usage
  let piece := fun p : I =>
    let f := p.val.1
    let g := p.val.2
    ((⟨u f,u g⟩ : Segment), (u g * r f - u f * r g)/(u g-u f), (r g-r f)/(u g-u f))
  have hseg (p : I) : (piece p).1.closed =
      Set.Icc (A.real.usage p.val.1) (A.real.usage p.val.2) := by
    simp only [piece, Segment.closed, hu]
  refine piecewise_of_closed_cover piece (fun q hq => ?_) (fun p q hq hp => ?_)
  · obtain ⟨ν,f,g,hf,hg,hl,hr⟩ := Arm.bracket h.1 h.standard.2.1 hq.1 hq.2.le
    refine ⟨⟨(f,g),hl.trans_le hr,ν,hf,hg⟩,?_⟩
    rw [hseg]
    exact ⟨hl.le,hr⟩
  · rw [hseg] at hp
    obtain ⟨ν,hf,hg⟩ := p.property.2
    rw [hF _ _ _ hf hg p.property.1 q hq hp]
    simp only [piece, leftWeight,rightWeight,hu,Rat.cast_div,Rat.cast_sub,Rat.cast_mul]
    ring

theorem RationalArm.good.piece_equilibrium (h : A.good) (i : State d) :
    piecewiseQA (fun q => A.real.equilibrium q i) := by
  choose r hr using fun f => h.rat_station f i
  apply h.pieces _ r
  intro f g ν hf hg hlt q hq hp
  rw [Arm.equilibrium,h.interval_unique hf hg hlt hp (h.opt hq),Arm.interpolate,
    marg_combo,PiLp.add_apply,PiLp.smul_apply,PiLp.smul_apply,smul_eq_mul,smul_eq_mul]
  simp [Arm.ruleOcc,hr]

theorem RationalArm.good.piece_z (h : A.good) (i : State d) (a : Bool) :
    piecewiseQA (fun q => z q (A.real.equilibrium q) i a) := by
  choose r hr using fun f => h.rat_occ f i a
  apply h.pieces _ r
  intro f g ν hf hg hlt q hq hp
  rw [h.equilibrium_z hq,h.interval_unique hf hg hlt hp (h.opt hq)]
  simp only [Arm.interpolate, Pi.add_apply,Pi.smul_apply,smul_eq_mul,hr]

end Competing
