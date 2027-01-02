module
public import Solutions.Assembly.Fade

/-! Discharge the register obligation of the logical inventory
for every compiled program. Also check a cold start explicitly. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing.Calendar.Assembly
open Machine
variable {I : Type} {v u p a b : ℝ}
open Logic
namespace Spec
open Wire Line
variable [Fintype I] {S : Spec I} {n : ℕ} {F : V n → V n} {T : Set (V n)}
  {r : V n → Wire S → ℝ} {x : V n} {c : ℝ}

theorem decay (S : Spec I) : S.program.Decays := by
  intro p b c hp hb hc
  rcases hb with rfl|rfl
  · refine ⟨fun i => if i = sync .ready then active p else 0,fun i => ?_,?_⟩
    · change (if (emit i : Wire S) = sync .ready then active p else 0) = 0
      simp
    intro n F T h r hr hu hs x hx
    have H : S.Loop F T r p c := by
      refine ⟨h,hr,hu,fun y hy i => ?_,hp,hc⟩
      rw [hs _ hy,program,Line.update]
      rfl
    funext i
    split
    next hi => rw [hi,H.ready x hx]
    next hi => exact H.dark hx _ hi
  refine ⟨fun _ => 0,fun _ => rfl,?_⟩
  intro n F T h r _ hu hs x hx
  obtain ⟨y,hy,rfl⟩ := h.onto hx
  funext i
  exact (hs _ hy i).trans (read_zero ((S.program.sleep hp.unit hp.bit.unit hc (hu y hy) i).trans
    (by norm_num)))

theorem link_blank (S : Spec I) (k e) : S.linkValue (fun _ => 0) k e = 0 := by
  unfold linkValue
  cases k
  · cases e <;> simp [link]
  rw [link];split <;> simp

theorem blank (S : Spec I) (hp : p ≤ 1) (hc : 0 ≤ c) (i) :
    read (S.program.step p 0 c 0 (fun _ => 0) i) = 0 := by
  rw [program,Line.update]
  apply gate_off hp
  cases i with
  | sync j => cases j <;> simp [row,syncRow,hc]
  | bank j =>
    rw [row,at_add,at_smul,link_free,link_blank,mul_zero,zero_add]
    cases j with
    | scale | weight => simp [sourceRow]
    | data i => rw [sourceRow];cases S.source i <;> simp
  | layer k e =>
    rw [row,eval_pre]
    cases e.val <;> simp [Form.pre,link_blank]
  | shift i j => rw [row];split <;> simp
  | _ => simp [row]

end Spec
end Competing.Calendar.Assembly
