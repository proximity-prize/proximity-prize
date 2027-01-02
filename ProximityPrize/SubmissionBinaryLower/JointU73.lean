import ProximityPrize.SubmissionBinaryLower.TAsymJet70
import ProximityPrize.SubmissionBinaryLower.ConicU73
set_option Elab.async false
set_option linter.all false
section
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.DE
open Fq Polynomial ubl lY Fl ubQ jZ
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "emb" => (algebraMap BF64 K)
attribute [local irreducible] jF
variable {D:kA}{s:pX D}{p q:K[X]}{R T:E}
lemma lZp(c:A73.uz1 ((algebraMap K L).comp emb))(A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
  (J e:K[X])(r:J≠0)(l:e≠0)
  (n:A.tA B=J^(2^3))(k:B.den=e^(2^3))
  (num:2^3*J.natDegree=524288+B.den.natDegree)
  (b:Finset L):
  let U:=Kr (C A.eta) B.num B.den
  let m:=Sw (A.tA B) U b
  m<=(U.natDegree:ℤ) /\
  (U.natDegree<=25856\/38464<=U.natDegree\/U.natDegree<=4*B.den.natDegree+1728 \/
    (25856<=U.natDegree/\U.natDegree<=38464/\4*B.den.natDegree+1728<=U.natDegree /\
      5*m<=71546+2*(U.natDegree:ℤ))):=by
 intro U m
 obtain⟨S,a,f,dy,dz,bound⟩:=am9 A B 3 J e r l n k num b anF aFZ 65536
  (by decide) (Kt emb anF 4 (by decide) (by decide+kernel)) eC8
 change S.U.natDegree=U.natDegree at dy
 change ∀ M:ℕ,Witness S M->Sw (A.tA B) U b<=(M:ℤ) at bound
 have t:S.U.natDegree=max (32*S.e.natDegree+16) (32*a.natDegree):=f.top
 change B.den.natDegree=8*S.e.natDegree at dz
 have w:=bound _ (f.witness (f.direct S.U.natDegree le_rfl))
 refine⟨by rw[<-dy];exact w,?_⟩
 by_cases u:U.natDegree<=25856
 ·exact .inl u
 by_cases o:38464<=U.natDegree
 ·exact .inr (.inl o)
 by_cases j:U.natDegree<=4*B.den.natDegree+1728
 ·exact .inr (.inr (.inl j))
 let h:=(71546+2*S.U.natDegree)/5
 have g:S.e.natDegree<=600\/S.e.natDegree+54<=a.natDegree:=by
  right
  omega
 have d:=Frame.lPa c f (by omega) (by omega) (by omega) (.inl g)
   6010 2 1202 5 h (by decide) rfl (by decide) (by omega)
   (by unfold h;omega) (by decide) (by decide) (by unfold h;omega) (by decide)
 have v:=bound _ d
 refine .inr (.inr (.inr ⟨by omega,by omega,by omega,?_⟩))
 unfold m
 unfold h at v
 omega

lemma uCRW81(c:A73.uz1 ((algebraMap K L).comp emb))(A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
  (J e:K[X])(r:J≠0)(l:e≠0)
  (n:A.tA B=J^(2^3))(k:B.den=e^(2^3))
  (num:2^3*J.natDegree=524288+B.den.natDegree)
  (b:Finset L):
  let U:=Kr (C A.eta) B.num B.den
  let m:=Sw (A.tA B) U b
  m<=(U.natDegree:ℤ) /\
  (U.natDegree<=25856\/39904<=U.natDegree\/U.natDegree<=4*B.den.natDegree+1728 \/
    (25856<=U.natDegree/\U.natDegree<=39904/\4*B.den.natDegree+1728<=U.natDegree /\
      5*m<=71771+2*(U.natDegree:ℤ))):=by
 intro U m
 obtain⟨S,a,f,dy,dz,bound⟩:=am9 A B 3 J e r l n k num b anF aFZ 65536
  (by decide) (Kt emb anF 4 (by decide) (by decide+kernel)) eC8
 change S.U.natDegree=U.natDegree at dy
 change ∀ M:ℕ,Witness S M->Sw (A.tA B) U b<=(M:ℤ) at bound
 have t:S.U.natDegree=max (32*S.e.natDegree+16) (32*a.natDegree):=f.top
 change B.den.natDegree=8*S.e.natDegree at dz
 have w:=bound _ (f.witness (f.direct S.U.natDegree le_rfl))
 refine⟨by rw[<-dy];exact w,?_⟩
 by_cases u:U.natDegree<=25856
 ·exact .inl u
 by_cases o:39904<=U.natDegree
 ·exact .inr (.inl o)
 by_cases j:U.natDegree<=4*B.den.natDegree+1728
 ·exact .inr (.inr (.inl j))
 let h:=(71771+2*S.U.natDegree)/5
 have g:S.e.natDegree<=600\/S.e.natDegree+54<=a.natDegree:=by
  right
  omega
 have d:=Frame.lPa c f (by omega) (by omega) (by omega) (.inl g)
   6235 2 1247 5 h (by decide) rfl (by decide) (by omega)
   (by unfold h;omega) (by decide) (by decide) (by unfold h;omega) (by decide)
 have v:=bound _ d
 refine .inr (.inr (.inr ⟨by omega,by omega,by omega,?_⟩))
 unfold m
 unfold h at v
 omega
