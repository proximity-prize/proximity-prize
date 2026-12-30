import ProximityPrize.SubmissionBinaryLower.WallMass12868
set_option Elab.async false
set_option linter.all false
section ProofsWallMass12869
section
set_option maxHeartbeats 3300000
set_option maxRecDepth 6400
namespace ProximityPrize.SubmissionBinaryLower.ucG
open ucw
open Polynomial
open scoped Classical BigOperators
noncomputable section
open ubl ubY ucB ubQ ube
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend jK
local notation "emb" => (algebraMap BF64 K)
attribute [local irreducible] LY
variable {D:Mt} {s:Ra D} {p q:K[X]} {R T:E}
theorem SPw (A:Ym s p q R T)
  (B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q)
  (j:ℕ) (J e:K[X]) (jn:J≠0) (en:e≠0)
  (gd:A.WT B=J^(2^j)) (ed:B.den=e^(2^j))
  (num:2^j*J.natDegree=524288+B.den.natDegree)
  (ON:Finset L):
  let U:=ACN (C A.eta) B.num B.den
  let y:ℤ:=U.natDegree
  let m:=AM7 (A.WT B) U ON
  ((2^j:ℕ):ℤ)=128 ->
   (256<=y/\ y<=8192/\ 5*m<=2*y+400) \/8448<=y:=by
 intro U y m hh
 have yL:=(usJ A B j J e jn en gd ed num ON).BKU hh
 have hp:j=7:=by
  have e2:(2:ℕ)^j=2^7:=by exact_mod_cast hh
  exact Nat.pow_right_injective (by decide:2>(1:ℕ)) e2
 subst j
 obtain ⟨S,a,f,dy,dz,bound⟩:=BK6 A B 7 J e jn en gd ed num ON AHr AG6 4096
  (by decide) (udv emb AHr 8 (by decide) (by decide+kernel)) C6x
 change S.U.natDegree=U.natDegree at dy
 change ∀ M:ℕ,Witness S M→m<=(M:ℤ) at bound
 have t:S.U.natDegree=max (512*S.e.natDegree+256) (512*a.natDegree):=f.top
 by_cases small:y<=1536
 .unfold y m U at*
  omega
 by_cases hi:y<=8192
 .left
  unfold y at*
  have c:=bound _ (f.witness (ut4.BTl emb f (by omega) (by omega)))
  omega
 right
 unfold y at*
 omega
end
end ProximityPrize.SubmissionBinaryLower.ucG
end
end ProofsWallMass12869
section ProofsWallMass6469
section
set_option maxHeartbeats 3300000
set_option maxRecDepth 6400
namespace ProximityPrize.SubmissionBinaryLower.ucG
open ucw
open Polynomial
open scoped Classical BigOperators
noncomputable section
open ubl ubY ucB ubQ ube
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend jK
local notation "emb" => (algebraMap BF64 K)
attribute [local irreducible] LY
variable {D:Mt} {s:Ra D} {p q:K[X]} {R T:E}
theorem SPy (A:Ym s p q R T)
  (B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q)
  (j:ℕ) (J e:K[X]) (jn:J≠0) (en:e≠0)
  (gd:A.WT B=J^(2^j)) (ed:B.den=e^(2^j))
  (num:2^j*J.natDegree=524288+B.den.natDegree)
  (ON:Finset L):
  let U:=ACN (C A.eta) B.num B.den
  let y:ℤ:=U.natDegree
  let m:=AM7 (A.WT B) U ON
  ((2^j:ℕ):ℤ)=64 ->
   (y<=2560) \/(2560<=y/\ y<=9344/\ 20*m<=11*y) \/
   (9472<=y/\ y<=11904/\ 25*m<=13*y) \/
   (12032<=y/\ y<=14208/\ 255*m<=13056+128*y) \/14336<=y:=by
 intro U y m hh
 have yL:=(usJ A B j J e jn en gd ed num ON).GSE hh
 have hp:j=6:=by
  have e2:(2:ℕ)^j=2^6:=by exact_mod_cast hh
  exact Nat.pow_right_injective (by decide:2>(1:ℕ)) e2
 subst j
 obtain ⟨S,a,f,dy,sep,dz,bound⟩:=urb A B 6 J e jn en gd ed num ON ABx AAZ 8192
  (by decide) (udv emb ABx 7 (by decide) (by decide+kernel)) Ci1
 change S.U.natDegree=U.natDegree at dy
 change ∀ M:ℕ,Witness S M→m<=(M:ℤ) at bound
 have t:S.U.natDegree=max (256*S.e.natDegree+128) (256*a.natDegree):=f.top
 by_cases small:y<=11904
 .unfold y m U at*
  omega
 by_cases ZU:14336<=y
 .exact Or.inr<| Or.inr<| Or.inr<| Or.inr ZU
 have hd:(linear emb AAZ).natDegree=8192:=udv emb AAZ 13 (by decide) (by decide+kernel)
 unfold y at*
 let M:=(8192+384+S.U.natDegree)/3
 have MG:=f.u1E hd 1 128 384 3 M (by omega) (.inr ⟨by omega,by omega⟩)
  (by decide) (by decide) (by unfold M;omega) (by decide)
 have u0:=f.witness MG
 let B0:=(13056+128*S.U.natDegree)/255
 have u1:=f.ujm sep hd u0 55 4864 128 255 B0 (by omega)
  (by unfold M;omega) (by unfold B0;omega) (by decide) (by decide)
  (by unfold B0;omega) (by decide)
 have v:=bound _ u1
 unfold B0 at v
 omega
end
end ProximityPrize.SubmissionBinaryLower.ucG
end
end ProofsWallMass6469
