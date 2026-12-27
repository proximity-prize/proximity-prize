import ProximityPrize.SubmissionBinaryLower.ProbePass72
set_option Elab.async false

set_option linter.all false
set_option maxHeartbeats 2300000
set_option maxRecDepth 6200
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet.Probe72
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace B6430Wall1R B6430Wall1Hasse2
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
open B6444Field
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "jK" => (algebraMap K L)
local notation "emb" => (algebraMap BF64 K)
attribute [local irreducible] Ndom
variable {D:KerD45Data} {s:KerD45Syzygy D} {p q:K[X]} {R T:E}
theorem native72 (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (j:ℕ) (J e:K[X]) (jn:J≠0) (en:e≠0)
  (gd:A.secondG B=J^(2^j)) (ed:B.den=e^(2^j))
  (num:2^j*J.natDegree=524288+B.den.natDegree)
  (sites:Finset L) (d:ℤ):
  let U:=alphaY (C A.eta) B.num B.den
  let y:ℤ:=U.natDegree
  let z:ℤ:=B.den.natDegree
  let H:ℤ:=((2^j:ℕ):ℤ)
  (∀k:ℤ,k=1024∨k=4096→4*z+k≤y→
   (∀i,4*H*((e.map jK*hasseDeriv i (J.map jK)+J.map jK*hasseDeriv i (e.map jK)).natDegree:ℤ)
     ≤8*z+(y-4*z-k))→k≤d)→ min H 2048=64→Cases z y (Mass (A.secondG B) U sites) d:=by
 intro U y z H reb hh
 have hj:j=6:=by
  have hp:((2^j:ℕ):ℤ)=64:=by unfold H at hh;omega
  have h:(2:ℕ)^j=2^6:=by exact_mod_cast hp
  exact Nat.pow_right_injective (by decide:2>(1:ℕ)) h
 subst j
 by_cases big:13568≤y
 ·exact Or.inr (.inl big)
 have ld: (linear emb low6).natDegree=128:=linear_degree emb low6 7 degreeCheck67low6.1 degreeCheck67low6.2
 have hd: (linear emb high6).natDegree=8192:=linear_degree emb high6 13 degreeCheck67high6.1 degreeCheck67high6.2
 obtain ⟨S,a,f,ej,_,dy,_,dz,bound⟩:=prepareExact66 A B 6 J e jn en gd ed num sites low6 high6 8192
  (by decide) ld split6
 change S.U.natDegree=U.natDegree at dy
 change B.den.natDegree=64*S.e.natDegree at dz
 change Frame S 256 8192 (linear emb high6) (linear emb low6) a at f
 have de:S.e=e:=by
  have dx:=A.locator_degree_exact_6422 B 6 J e gd ed (linear emb low6) (linear emb high6) ld split6
  change U.natDegree=max (128+4*B.den.natDegree) (256*(J+linear emb high6*e).natDegree) at dx
  have tt:S.U.natDegree=max (256*S.e.natDegree+128) (256*a.natDegree):=f.top
  have eq:linear emb high6*(S.e-e)=J+linear emb high6*e-a:=by
   rw[←ej,f.ej]
   linear_combination -(linear emb high6*e)*CharTwo.two_eq_zero (R:=K[X])
  by_contra ne
  have hn:linear emb high6≠0:=by intro n;rw[n,natDegree_zero] at hd;omega
  have le:=(natDegree_sub_le (J+linear emb high6*e) a)
  rw[←eq,natDegree_mul hn (sub_ne_zero.mpr ne),hd] at le
  unfold y at big
  omega
 apply pass72 emb f z y _ d (by unfold z;omega) (by unfold y;omega)
   (fun t ht=>bound t (f.witness ht))
 intro k ok low cap
 apply reb k ok low
 intro i
 change 256*((hasseD i (J.map jK) (e.map jK)).natDegree:ℤ)≤_
 rw[hasseD_map,natDegree_map_eq_of_injective (algebraMap K L).injective,←ej,←de]
 exact cap i
end ProximityPrize.SubmissionBinaryLower.B6444Jet.Probe72
