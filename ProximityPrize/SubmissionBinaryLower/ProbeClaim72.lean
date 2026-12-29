import ProximityPrize.SubmissionBinaryLower.ProbePass72
set_option Elab.async false
set_option linter.all false
section
set_option maxHeartbeats 2300000
set_option maxRecDepth 6200
namespace ProximityPrize.SubmissionBinaryLower.ucG.umB
open Polynomial ubl ubY ucB ubQ ube ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
open ucw
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "jK" => (algebraMap K L)
local notation "emb" => (algebraMap BF64 K)
attribute [local irreducible] Ndom
variable {D:ubN} {s:ubh D} {p q:K[X]} {R T:E}
theorem uA9U (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (j:ℕ) (J e:K[X]) (jn:J≠0) (en:e≠0)
  (gd:A.secondG B=J^(2^j)) (ed:B.den=e^(2^j))
  (num:2^j*J.natDegree=524288+B.den.natDegree)
  (sites:Finset L) (d:ℤ):
  let U:=alphaY (C A.eta) B.num B.den
  let y:ℤ:=U.natDegree
  let z:ℤ:=B.den.natDegree
  let H:ℤ:=((2^j:ℕ):ℤ)
  (∀k:ℤ,k=1024\/k=2048\/k=4096->4*z+k<=y->
   (∀i,4*H*((e.map jK*hasseDeriv i (J.map jK)+J.map jK*hasseDeriv i (e.map jK)).natDegree:ℤ)
     <=8*z+(y-4*z-k))->k<=d)-> min H 2048=64->Cases z y (Mass (A.secondG B) U sites) d:=by
 intro U y z H reb hh
 have hj:j=6:=by
  have hp:((2^j:ℕ):ℤ)=64:=by unfold H at hh;omega
  have h:(2:ℕ)^j=2^6:=by exact_mod_cast hp
  exact Nat.pow_right_injective (by decide:2>(1:ℕ)) h
 subst j
 by_cases big:16384<=y
 .exact ⟨Or.inr (.inl (by omega)),Or.inr (.inl big)⟩
 have ld: (linear emb low6).natDegree=128:=udv emb low6 7 ujt.1 ujt.2
 have hd: (linear emb high6).natDegree=8192:=udv emb high6 13 unA.1 unA.2
 obtain ⟨S,a,f,ej,_,dy,_,dz,bound⟩:=uAHP A B 6 J e jn en gd ed num sites low6 high6 8192
  (by decide) ld split6
 change S.U.natDegree=U.natDegree at dy
 change B.den.natDegree=64*S.e.natDegree at dz
 change Frame S 256 8192 (linear emb high6) (linear emb low6) a at f
 have de:S.e=e:=by
  have dx:=A.u0d B 6 J e gd ed (linear emb low6) (linear emb high6) ld split6
  change U.natDegree=max (128+4*B.den.natDegree) (256*(J+linear emb high6*e).natDegree) at dx
  have tt:S.U.natDegree=max (256*S.e.natDegree+128) (256*a.natDegree):=f.top
  have eq:linear emb high6*(S.e-e)=J+linear emb high6*e-a:=by
   rw[<-ej,f.ej]
   linear_combination -(linear emb high6*e)*CharTwo.two_eq_zero (R:=K[X])
  by_contra ne
  have hn:linear emb high6≠0:=by intro n;rw[n,natDegree_zero] at hd;omega
  have le:=(natDegree_sub_le (J+linear emb high6*e) a)
  rw[<-eq,natDegree_mul hn (sub_ne_zero.mpr ne),hd] at le
  unfold y at big
  omega
 apply pass72 emb f z y _ d (by unfold z;omega) (by unfold y;omega)
   (fun t ht=>bound t (f.witness ht))
 intro k ok low cap
 apply reb k ok low
 intro i
 change 256*((hasseD i (J.map jK) (e.map jK)).natDegree:ℤ)<=_
 rw[hasseD_map,natDegree_map_eq_of_injective (algebraMap K L).injective,<-ej,<-de]
 exact cap i
end ProximityPrize.SubmissionBinaryLower.ucG.umB
end
set_option maxHeartbeats 1400000
set_option maxRecDepth 5800
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
open ucG.umB
def Cuts72 (z y m d:ℚ):Prop:=
 ( y<=7000 \/ 13568<=y \/ 11*m<=20480+3*y \/
 (4*z+8192<=y /\ 4096<=d) \/ (4*z+4096<=y /\ y<=8448) \/
 (4*z+4096<=y /\ y<=8960 /\ 15*m<=61439+y /\ 1024<=d) \/
 (4*z+4096<=y /\ 9216<=y /\ 15*m<=61439+y /\ 1024<=d) \/
 (4*z+4096<=y /\ 9472<=y /\ 15*m<=61439+y) \/
 (4*z+4096<=y /\ 10240<=y /\ 13*m<=53247+y)) /\
 (y<=5376\/16384<=y\/(y<=9344/\10*m<=4*y+1500)\/(9472<=y/\11*m<=17770+3*y)\/(y=4*z+8192/\4096<=d)\/(y=4*z+4096/\2048<=d)\/(y=4*z+4096/\1024<=d/\4*m<=7600+y)\/(y=4*z+12288/\16*m<=69631+y)\/(y<=6912/\4*z+2048<=y))
def uAnw (P:ℤ) (sel:FifthJet.Trial) (z y Δ S W:ℚ):Prop:=
  4*S+42*P<=21*(8*z+(y-4*z))+12*max 0 Δ /\
  match sel with
  | .psi => 2*W+10*P<=28*z+5*(y-4*z)+2*max 0 Δ
  | .aux => 2*W+10*P<=36*z+5*(y-4*z)
  | .skip => 2*W<=0
theorem uAZ9 {P z y Δ d S W:ℤ} {sel:FifthJet.Trial}
 (extra:2*P<=d)
 (g:4*S<=21*(8*z+(y-4*z-d))+12*max 0 Δ)
 (p:2*W<=sel.umu z (y-4*z-d) Δ):
 uAnw P sel z y Δ S W:=by
 constructor
 .exact_mod_cast (show 4*S+42*P<=21*(8*z+(y-4*z))+12*max 0 Δ by omega)
 .cases sel <;> simp only [FifthJet.Trial.umu] at p
  .exact_mod_cast (show 2*W+10*P<=28*z+5*(y-4*z)+2*max 0 Δ by omega)
  .exact_mod_cast (show 2*W+10*P<=36*z+5*(y-4*z) by omega)
  .exact_mod_cast p
theorem plus72 (f:ℕ->ℤ) (y z t:ℤ) (nn:0<=t) (bound:4*z+t<=y)
 (cap:∀i,f i<=8*z+(y-4*z-t)):
 ∃d:ℤ,0<=d /\ 0<=y-4*z-d /\ (∀i,f i<=8*z+(y-4*z-d)) /\
 (∀k:ℤ,k=1024\/k=2048\/k=4096->4*z+k<=y->(∀i,f i<=8*z+(y-4*z-k))->k<=d) /\ t<=d:=by
 obtain ⟨d,dn,rest,ok,top⟩:=gain72 f y z (by omega) (fun i=>(cap i).trans (by omega))
 refine ⟨max d t,by omega,by omega,?_,fun k h a b=>(top k h a b).trans (le_max_left _ _),le_max_right _ _⟩
 intro i
 have h:=ok i
 have g:=cap i
 omega
def ujI (P:ℤ) (sel:FifthJet.Trial) (z y j Δ S W:ℚ):Prop:=
 uAnw P sel z y Δ S W /\
 (P=64->sel=.psi->∃ d:ℚ,
   4*S+21*d<=21*(8*z+(y-4*z))+12*max 0 Δ /\
   2*W+5*d<=28*z+5*(y-4*z)+2*max 0 Δ /\
   Cuts72 z y j d)
theorem uDGY {P z y j Δ d S W:ℤ} {sel:FifthJet.Trial}
 (g:4*S<=21*(8*z+(y-4*z-d))+12*max 0 Δ)
 (p:2*W<=sel.umu z (y-4*z-d) Δ)
 (extra:2*P<=d) (yes:P=64->Cases z y j d):ujI P sel z y j Δ S W:=by
 refine ⟨uAZ9 extra g p,?_⟩
 intro eq ψ
 subst sel
 simp only [FifthJet.Trial.umu] at p
 refine ⟨d,?_,?_,?_⟩
 .exact_mod_cast (show 4*S+21*d<=21*(8*z+(y-4*z))+12*max 0 Δ by omega)
 .exact_mod_cast (show 2*W+5*d<=28*z+5*(y-4*z)+2*max 0 Δ by omega)
 .have t:=yes eq
  unfold Cases at t
  unfold Cuts72
  exact_mod_cast t
theorem uD1G {z y Δ d S W:ℤ} {sel:FifthJet.Trial} (dn:0<=d)
 (g:4*S<=21*(8*z+(y-d))+12*max 0 Δ)
 (p:2*W<=sel.umu z (y-d) Δ):
  4*S<=21*(8*z+y)+12*max 0 Δ /\ 2*W<=sel.umu z y Δ:=by
 cases sel <;> simp only [FifthJet.Trial.umu] at * <;> omega
end ProximityPrize.SubmissionBinaryLower.ube.ubf
