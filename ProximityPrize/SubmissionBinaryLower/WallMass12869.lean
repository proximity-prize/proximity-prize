import ProximityPrize.SubmissionBinaryLower.WallMass12868
set_option Elab.async false
set_option linter.all false
section ProofsWallMass12869
section
set_option maxHeartbeats 3300000
set_option maxRecDepth 6400
namespace ProximityPrize.SubmissionBinaryLower.DE
open Fq
open Polynomial
open scoped Classical BigOperators
noncomputable section
open ubl lY Fl ubQ jZ
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend jK
local notation "emb" => (algebraMap BF64 K)
attribute [local irreducible] jF
variable {D:kA}{s:pX D}{p q:K[X]}{R T:E}
lemma l2F(A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
  (j:ℕ)(J e:K[X])(n:J≠0)(h:e≠0)
  (k:A.tA B=J^(2^j))(g:B.den=e^(2^j))
  (num:2^j*J.natDegree=524288+B.den.natDegree)
  (b:Finset L):
  let U:=Kr (C A.eta) B.num B.den
  let y:ℤ:=U.natDegree
  let m:=Sw (A.tA B) U b
  ((2^j:ℕ):ℤ)=128 ->
   (256<=y/\y<=8192/\5*m<=2*y+400)\/8448<=y:=by
 intro U y m l
 have r:=(usJ A B j J e n h k g num b).p128 l
 have v:j=7:=by
  have o:(2:ℕ)^j=2^7:=by exact_mod_cast l
  exact Nat.pow_right_injective (by decide:2>(1:ℕ)) o
 subst j
 obtain⟨S,a,f,dy,dz,bound⟩:=am9 A B 7 J e n h k g num b Qm Os 4096
  (by decide) (Kt emb Qm 8 (by decide) (by decide+kernel)) aRl
 change S.U.natDegree=U.natDegree at dy
 change ∀ M:ℕ,Witness S M->m<=(M:ℤ) at bound
 have t:S.U.natDegree=max (512*S.e.natDegree+256) (512*a.natDegree):=f.top
 by_cases d:y<=1536
 ·unfold y m U at *
  omega
 by_cases u:y<=8192
 ·left
  unfold y at *
  have c:=bound _ (f.witness (ut4.aLH emb f (by omega) (by omega)))
  omega
 right
 unfold y at *
 omega
end
end ProximityPrize.SubmissionBinaryLower.DE
end
end ProofsWallMass12869
section ProofsWallMass6469
section
set_option maxHeartbeats 3300000
set_option maxRecDepth 6400
namespace ProximityPrize.SubmissionBinaryLower.DE
open Fq
open Polynomial
open scoped Classical BigOperators
noncomputable section
open ubl lY Fl ubQ jZ
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend jK
local notation "emb" => (algebraMap BF64 K)
attribute [local irreducible] jF
variable {D:kA}{s:pX D}{p q:K[X]}{R T:E}
lemma l2H(A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
  (j:ℕ)(J e:K[X])(u:J≠0)(l:e≠0)
  (n:A.tA B=J^(2^j))(k:B.den=e^(2^j))
  (num:2^j*J.natDegree=524288+B.den.natDegree)
  (b:Finset L):
  let U:=Kr (C A.eta) B.num B.den
  let y:ℤ:=U.natDegree
  let m:=Sw (A.tA B) U b
  ((2^j:ℕ):ℤ)=64 ->
   (y<=2560)\/(2560<=y/\y<=9344/\20*m<=11*y) \/
   (9472<=y/\y<=11904/\25*m<=13*y) \/
   (12032<=y/\y<=14208/\255*m<=13056+128*y)\/14336<=y:=by
 intro U y m r
 have x:=(usJ A B j J e u l n k num b).refined64x76 r
 have G:j=6:=by
  have w:(2:ℕ)^j=2^6:=by exact_mod_cast r
  exact Nat.pow_right_injective (by decide:2>(1:ℕ)) w
 subst j
 obtain⟨S,a,f,dy,sep,dz,bound⟩:=urb A B 6 J e u l n k num b Ih FY 8192
  (by decide) (Kt emb Ih 7 (by decide) (by decide+kernel)) aLI
 change S.U.natDegree=U.natDegree at dy
 change ∀ M:ℕ,Witness S M->m<=(M:ℤ) at bound
 have t:S.U.natDegree=max (256*S.e.natDegree+128) (256*a.natDegree):=f.top
 by_cases h:y<=11904
 ·unfold y m U at *
  omega
 by_cases c:14336<=y
 ·exact Or.inr <| Or.inr <| Or.inr <| Or.inr c
 have o:(linear emb FY).natDegree=8192:=Kt emb FY 13 (by decide) (by decide+kernel)
 unfold y at *
 let M:=(8192+384+S.U.natDegree)/3
 have g:=f.u1E o 1 128 384 3 M (by omega) (.inr ⟨by omega,by omega⟩)
  (by decide) (by decide) (by unfold M;omega) (by decide)
 have z:=f.witness g
 let d:=(13056+128*S.U.natDegree)/255
 have D:=f.ujm sep o z 55 4864 128 255 d (by omega)
  (by unfold M;omega) (by unfold d;omega) (by decide) (by decide)
  (by unfold d;omega) (by decide)
 have v:=bound _ D
 unfold d at v
 omega
