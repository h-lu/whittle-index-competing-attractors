module
public import Solutions.Profile.Programs
public import Candidates.Coding

/-! Exact profile and inverse programs for any of the allowed covariance
matrices. The programs may use constants fixed by this single construction. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Function
open scoped Classical
namespace Competing.Candidate
open Spectrum Gauss Alg
variable {d : ℕ} {C : Construction d}

theorem gaussian_profile (hs : C.sigma.PosDef) : profileLaw C := by
  obtain ⟨hm,hb,M,hr⟩ := shape hs
  change Set.BijOn C.profile unit unit at hb
  have h1 : QR key (fun r => (r.q:ℝ)) := (PR.input key).fst.unname.qr
  have h2 : QR (id : ℚ → _) (fun q => (clamp q:ℝ)) :=
    ((PR.input id).map pr_clamp).qr
  unfold profileLaw
  dsimp only
  rw [show (⟨0,1⟩ : Segment).closed = unit from closed_U]
  refine ⟨hm,hb,profile_cont hs,with_modulus hr.1 (fun x hx y hy => (hr.2 x hx y hy).1)
    (forward (approx_profile h1 hs Request.mem)),with_modulus hr.1 ?_
      (inverse hr hb (approx_profile h2 hs clamp_in))⟩
  intro x hx y hy
  have he := (hr.2 _ (hb.surjOn.mapsTo_invFunOn hx) _ (hb.surjOn.mapsTo_invFunOn hy)).2
  rwa [hb.surjOn.rightInvOn_invFunOn hx,hb.surjOn.rightInvOn_invFunOn hy] at he

theorem transferData.profile (ht : transferData C) : profileLaw C :=
  gaussian_profile ht.2.2.2.2.1

end Competing.Candidate
