module
public import Solutions.Passage.UniformMesh

/-! Finite data for a uniform search. Only the interval endpoints are
read. A point and a singleton interval use exactly the same tests. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Real Finset Filter Topology
open scoped Classical
namespace Competing.Alg
variable {d : ℕ} {D : Arm d} {R : Domain d}

structure MeshPack where
  k : ℕ
  r : ℚ
  n : ℕ
  M : ℕ
  tables : List (List ℚ × List ℚ)
  deriving Inhabited

namespace MeshPack

def equiv : MeshPack ≃ ℕ × ℚ × ℕ × ℕ × List (List ℚ × List ℚ) :=
  ⟨fun m => (m.k,m.r,m.n,m.M,m.tables),
    fun x => ⟨x.1,x.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2⟩,fun _ => rfl,fun _ => rfl⟩

instance : Primcodable MeshPack := Primcodable.ofEquiv _ equiv

def u (m : MeshPack) (d : ℕ) := gridRadius d m.n/2
def B (m : MeshPack) (d : ℕ) : ℝ := rankBound d m.n
def check (m : MeshPack) (D : Arm d) (R : Domain d) : Prop :=
  0 < m.r ∧ 0 < m.M ∧ flowL d * (1/(m.M:ℝ)) ≤ m.u d ∧
  ∀ j : Fin (m.M+1),
    let p := m.tables.getD j.val ([],[])
    D.mesh (sample R.lo R.hi m.M j.val) m.r (sitesR d m.k p.1) m.n (links d (m.n+1) p.2)

theorem sound {m : MeshPack} (hm : m.check D R) (hR : R.valid D) (hD : D.Stochastic)
    {q : ℝ} (hq : q ∈ R.set) : Nonempty (D.Guard q m.k m.r (m.B d) (m.u d)) := by
  obtain ⟨j,hj⟩ := hR.sample_close hq hm.2.1
  exact (hm.2.2.2 j).guard hD (by exact_mod_cast hm.1)
    ((mul_le_mul_of_nonneg_left hj (flowL_pos d).le).trans hm.2.2.1)

theorem encode_mesh {q r : ℝ} {k n : ℕ} (h : D.HasMesh q r k n) :
    ∃ p : List ℚ × List ℚ, D.mesh q r (sitesR d k p.1) n (links d (n+1) p.2) := by
  obtain ⟨a,T,ht⟩ := h
  obtain ⟨l,hl⟩ := site_exists a
  obtain ⟨w,hw⟩ := links_exists T
  refine ⟨(l,w),?_⟩
  have he : sitesR d k l = fun i => realVec (a i) := by unfold sitesR; rw [hl]
  simpa only [he,hw] using ht

theorem complete (hR : R.valid D) (hD : D.Stochastic) :
    ∃ k : ℕ, ∀ r : ℚ, 0 < r → ∃ m : MeshPack, m.k = k ∧ m.r = r ∧ m.check D R := by
  obtain ⟨k,hk⟩ := hR.meshes hD
  refine ⟨k,fun r hr => ?_⟩
  obtain ⟨n,hn⟩ := hk r (by exact_mod_cast hr)
  obtain ⟨m,hm⟩ := ((meshError_tendsto.const_mul (flowL d:ℝ)).eventually
    (gt_mem_nhds (show flowL d * (0:ℝ) < gridRadius d n / 2 by
      rw [mul_zero]; exact half_pos (gridRadius_pos hD.1 n)))).exists
  choose p hp using fun j : Fin (m+1+1) => encode_mesh (hn _ (hR.sample_mem (m+1) j.val))
  refine ⟨⟨k,r,n,m+1,List.ofFn p⟩,rfl,rfl,hr,Nat.succ_pos _,?_,?_⟩
  · simpa only [u,Nat.cast_add,Nat.cast_one,meshError] using (le_of_lt hm)
  · intro j
    have he : (List.ofFn p).getD j.val ([],[]) = p j := by
      rw [List.getD_eq_getElem?_getD,List.getElem?_ofFn,dite_eq_left j.isLt]
      rfl
    simpa only [he] using hp j

end MeshPack

structure PassPack where
  mesh : MeshPack
  eps : ℚ
  τ : ℚ
  n : ℕ
  N : ℕ
  δ : ℚ
  deriving Inhabited

namespace PassPack

def equiv : PassPack ≃ MeshPack × ℚ × ℚ × ℕ × ℕ × ℚ :=
  ⟨fun w => (w.mesh,w.eps,w.τ,w.n,w.N,w.δ),
    fun x => ⟨x.1,x.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2⟩,fun _ => rfl,fun _ => rfl⟩

instance : Primcodable PassPack := Primcodable.ofEquiv _ equiv

def γ (w : PassPack) : ℚ := w.τ/4

def rateTest (D : Arm d) (τ δ : ℝ) (N : ℕ) : Prop :=
  0 < N ∧ 0 < δ ∧
  D.stepMod^2 * (δ+2*(d/(N:ℝ))) ≤ (τ/4)^2 ∧
  (4*(D.stepConstant+d+1))^2 ≤ (τ/4)^2 * N

def check (w : PassPack) (D : Arm d) (R : Domain d) (η : ℝ) : Prop :=
  w.mesh.check D R ∧
  (0 < w.eps ∧ D.stepMod^2 * (2*w.mesh.r) ≤ (w.eps:ℝ)^2 ∧
   w.mesh.k * (w.eps:ℝ) ≤ η/4) ∧
  (0 < w.n ∧ Arm.lengthBound w.mesh.k (w.mesh.B d) (w.mesh.u d) D.amp ≤ w.n) ∧
  (0 < w.τ ∧ w.τ ≤ 1 ∧ (w.τ:ℝ) ≤ (w.mesh.u d)^2 ∧
   (w.n+1:ℝ)*w.τ ≤ η/4) ∧
  rateTest D w.τ w.δ w.N ∧ (w.n:ℝ) ≤ w.γ*w.N

end PassPack
end Competing.Alg
