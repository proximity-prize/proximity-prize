import ProximityPrize.SubmissionBinaryLower.ProbeNative72
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5800
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
open ucG.umB
def Cuts72 (z y m d:ℚ):Prop:=
 ( y≤7000 ∨ 13568≤y ∨ 11*m≤20480+3*y ∨
 (4*z+8192≤y ∧ 4096≤d) ∨ (4*z+4096≤y ∧ y≤8448) ∨
 (4*z+4096≤y ∧ y≤8960 ∧ 15*m≤61439+y ∧ 1024≤d) ∨
 (4*z+4096≤y ∧ 9216≤y ∧ 15*m≤61439+y ∧ 1024≤d) ∨
 (4*z+4096≤y ∧ 9472≤y ∧ 15*m≤61439+y) ∨
 (4*z+4096≤y ∧ 10240≤y ∧ 13*m≤53247+y)) ∧
 (y≤5376∨16384≤y∨(y≤9344∧10*m≤4*y+1500)∨(9472≤y∧11*m≤17770+3*y)∨(y=4*z+8192∧4096≤d)∨(y=4*z+4096∧2048≤d)∨(y=4*z+4096∧1024≤d∧4*m≤7600+y)∨(y=4*z+12288∧16*m≤69631+y)∨(y≤6912∧4*z+2048≤y))
def uAnw (P:ℤ) (sel:FifthJet.Trial) (z y Δ S W:ℚ):Prop:=
  4*S+42*P≤21*(8*z+(y-4*z))+12*max 0 Δ ∧
  match sel with
  | .psi => 2*W+10*P≤28*z+5*(y-4*z)+2*max 0 Δ
  | .aux => 2*W+10*P≤36*z+5*(y-4*z)
  | .skip => 2*W≤0
theorem uAZ9 {P z y Δ d S W:ℤ} {sel:FifthJet.Trial}
 (extra:2*P≤d)
 (g:4*S≤21*(8*z+(y-4*z-d))+12*max 0 Δ)
 (p:2*W≤sel.umu z (y-4*z-d) Δ):
 uAnw P sel z y Δ S W:=by
 constructor
 ·exact_mod_cast (show 4*S+42*P≤21*(8*z+(y-4*z))+12*max 0 Δ by omega)
 ·cases sel <;> simp only [FifthJet.Trial.umu] at p
  ·exact_mod_cast (show 2*W+10*P≤28*z+5*(y-4*z)+2*max 0 Δ by omega)
  ·exact_mod_cast (show 2*W+10*P≤36*z+5*(y-4*z) by omega)
  ·exact_mod_cast p
theorem plus72 (f:ℕ→ℤ) (y z t:ℤ) (nn:0≤t) (bound:4*z+t≤y)
 (cap:∀i,f i≤8*z+(y-4*z-t)):
 ∃d:ℤ,0≤d ∧ 0≤y-4*z-d ∧ (∀i,f i≤8*z+(y-4*z-d)) ∧
 (∀k:ℤ,k=1024∨k=2048∨k=4096→4*z+k≤y→(∀i,f i≤8*z+(y-4*z-k))→k≤d) ∧ t≤d:=by
 obtain ⟨d,dn,rest,ok,top⟩:=gain72 f y z (by omega) (fun i=>(cap i).trans (by omega))
 refine ⟨max d t,by omega,by omega,?_,fun k h a b=>(top k h a b).trans (le_max_left _ _),le_max_right _ _⟩
 intro i
 have h:=ok i
 have g:=cap i
 omega
def ujI (P:ℤ) (sel:FifthJet.Trial) (z y j Δ S W:ℚ):Prop:=
 uAnw P sel z y Δ S W ∧
 (P=64→sel=.psi→∃ d:ℚ,
   4*S+21*d≤21*(8*z+(y-4*z))+12*max 0 Δ ∧
   2*W+5*d≤28*z+5*(y-4*z)+2*max 0 Δ ∧
   Cuts72 z y j d)
theorem uDGY {P z y j Δ d S W:ℤ} {sel:FifthJet.Trial}
 (g:4*S≤21*(8*z+(y-4*z-d))+12*max 0 Δ)
 (p:2*W≤sel.umu z (y-4*z-d) Δ)
 (extra:2*P≤d) (yes:P=64→Cases z y j d):ujI P sel z y j Δ S W:=by
 refine ⟨uAZ9 extra g p,?_⟩
 intro eq ψ
 subst sel
 simp only [FifthJet.Trial.umu] at p
 refine ⟨d,?_,?_,?_⟩
 ·exact_mod_cast (show 4*S+21*d≤21*(8*z+(y-4*z))+12*max 0 Δ by omega)
 ·exact_mod_cast (show 2*W+5*d≤28*z+5*(y-4*z)+2*max 0 Δ by omega)
 ·have t:=yes eq
  unfold Cases at t
  unfold Cuts72
  exact_mod_cast t
theorem uD1G {z y Δ d S W:ℤ} {sel:FifthJet.Trial} (dn:0≤d)
 (g:4*S≤21*(8*z+(y-d))+12*max 0 Δ)
 (p:2*W≤sel.umu z (y-d) Δ):
  4*S≤21*(8*z+y)+12*max 0 Δ ∧ 2*W≤sel.umu z y Δ:=by
 cases sel <;> simp only [FifthJet.Trial.umu] at * <;> omega
end ProximityPrize.SubmissionBinaryLower.ube.ubf
