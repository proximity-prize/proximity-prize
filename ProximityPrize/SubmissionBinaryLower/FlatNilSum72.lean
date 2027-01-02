import ProximityPrize.SubmissionBinaryLower.TJoinBase72
import ProximityPrize.SubmissionBinaryLower.FlatSite72
import ProximityPrize.SubmissionBinaryLower.FlatZero72
set_option Elab.async false
set_option linter.all false
section
set_option maxHeartbeats 1200000
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh jZ ubQ
lemma lPJ{a:oY}{s:TerminalPointNumbers}{db f dt b u n D:ℤ}
  (q:aaH a s)(o:ukf db f dt a s)
  (d:Frame 5 0 a.qW b a.RO s.determinantRoot
    (2*s.terminalDenominator+s.finalSource) s.finalSource (s.secondNumerator-s.firstDirection)
    s.secondNumerator s.leading s.secondDenominator u n D)
  (_dbn:0<=db)(t:(s.finalSource+u)%8<=1)
  (p:u=0->0<n->0<s.secondNumerator->n-n%2<=D/\(D+s.finalSource<=0\/8∣D+2*s.finalSource))
  (ds:s.secondDenominator+s.leading+2*s.secondNumerator-(s.secondNumerator-s.firstDirection)-
    (2*s.terminalDenominator+s.finalSource)-s.finalSource-1<=D+u):
  let k:=s.determinantRoot
  let e:=s.finalSource
  let r:=2*s.terminalDenominator+e
  let g:=s.secondNumerator
  let w:=g-s.firstDirection
  let i:=a.qW
  404*db+316*f-632*dt<=157*k+159*r-2*e+69*w-298*g+88*i+157*D:=by
 dsimp only
 have h:=lOI d t p ds
 rcases o with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,c⟩|⟨rfl,rfl,_,_,_⟩
 ·simpa using h
 ·obtain⟨k,r,w,e⟩:=c.paid q
  have j:=d.ord
  have zd:=d.zd
  norm_num at j zd
  have m:=d.lo
  have l:=c.noG
  have lo:=c.low
  clear*-k r w e j zd m l lo
  omega
 clear*-h;omega
end ProximityPrize.SubmissionBinaryLower.T60
end
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
open Polynomial ubl lY Fl ubQ
open jZ ufC BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] jF
set_option maxHeartbeats 1600000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:kA}{s:pX D}{p q r:K[X]}{R T:E}
variable {A:CQ s p q R T}
variable {B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q}
open scoped Matrix
set_option maxRecDepth 7500
private lemma fri{v:K[X]}(d:v≠0)(S:Finset L)
  (b:HQ (ext (ji v))⊆S):
  (∑ x∈S,ord x (ext (ji v)))=(v.natDegree:ℤ):=by
 have c:ji v≠0:=fun a=>
  d ((IsFractionRing.injective K[X] E) (by simpa [ji] using a))
 rw[Fh _ S b,uec _ _ c,spatialDegree_algebraMap]
set_option maxHeartbeats 4700000 in
lemma lPI(data:A.OR B r)(a:aeF A r)
  (J e:K[X])(I:J≠0)(M:e≠0)
  (o:A.tA B=J^(2^5))(l:B.den=e^(2^5))
  (p:(J*e).derivative≠0)
  (f:EL)(C:rationalDerivative f≠0)(N:rho data=f^(2^0))
  (jS h j:K[X])(tn:j≠0)(F:jS≠0)(pn:h≠0)
  (t:∀ data:A.OR B r,um0 data jS h j)
  (h3:Z5.bHp (ext (A.Rq B)) f)
  (G:rationalDerivative (ext (ji (D.gj 1)/ji jF)*ext data.direction)=0)
  (W:rationalDerivative (uuL A B)=0)
  :ecZ (pU A B r) jS.natDegree h.natDegree j.natDegree:=by
 let U:=ext (A.Rq B)
 let S:=aOU A B∪HQ (rationalDerivative f/f)
 have hp:=aWT data a 5 0 (by decide) (.inr (by decide)) J e I M o l f C N
 have fn:=Z5.nz C
 obtain⟨δ,de,GA⟩:=hKj data a J e I M o l p f C N h3
 let χ:=rationalDerivative (uuL A B)
 let den:=ext (ji B.den)
 let P:=ext (ji (A.tA B))
 let c:=S∪HQ δ∪HQ χ∪HQ den ∪
   HQ (ext (ji j))∪HQ (ext (ji jS)) ∪
   HQ (ext (ji h))
 have Q:S⊆c:=by dsimp only[c];intro x q;simp[q]
 have V:=Oo data a 5 J e I M o l p c (Finset.subset_union_left.trans Q)
 have dn:=aO8 f fn C c (Finset.subset_union_right.trans Q)
 have ts:=fri tn c (by dsimp only[c];intro x q;simp only[Finset.mem_union,q,true_or,or_true])
 have cs:=fri F c (by dsimp only[c];intro x q;simp only[Finset.mem_union,q,true_or,or_true])
 have ps:=fri pn c (by dsimp only[c];intro x q;simp only[Finset.mem_union,q,true_or,or_true])
 have pt (x:L):
    let k:=ord x (ext A.adO)
    let e:=ord x (ext (A.Rq B))
    let r:=2*ord x (ext (A.aeo B))+e
    let g:=ord x (ext (ji (A.tA B)))
    let w:=g-ord x (ext R)
    let i:=Fb D x
    let b:=TN D x
    let v:=PA D x
    let d:=ord x (rationalDerivative f/f)
    404*ord x (ext (ji jS))+316*ord x (ext (ji h))-632*ord x (ext (ji j))<=157*k+159*r-2*e+69*w-298*g+88*i+157*d:=by
   obtain⟨kind,site⟩:=ujT D a.cap x
   obtain⟨m,pr⟩:=data.alx a.p0 a.bn a.qn a.p2 a.q2 a.r2
     a.Tn a.norm a.width a.cap a.aij x site
   obtain⟨_,ai,av⟩:=site.aiF
   have O:=hp x
   rw[ai,av] at O
   dsimp only
   rw[ai]
   have nn:0<=ord x (ext (ji jS)):=by
    rw[LD];exact Int.natCast_nonneg _
   have T:=GA x
   have y:=hJp data x J e o l C N pr G
   have pm:=t data x m kind site pr
   have eq:=y.1 W
   have z:=lPJ (u:=ord x f) (n:=ord x (f+1))
     (D:=ord x (rationalDerivative f/f)) pr pm O nn T.1 T.2.1 eq
   exact z
 have H:=Finset.sum_le_sum (s:=c) (fun x _=>pt x)
 simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,<-Finset.mul_sum,ts,cs,ps] at H
 exact lPH V dn H
