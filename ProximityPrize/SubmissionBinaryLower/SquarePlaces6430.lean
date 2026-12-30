import ProximityPrize.SubmissionBinaryLower.FlatNative70
import ProximityPrize.SubmissionBinaryLower.NativeCompanionFinite6432
import ProximityPrize.SubmissionBinaryLower.NativeCompanionFinite6435
import ProximityPrize.SubmissionBinaryLower.PackOfFourthVAB47
import ProximityPrize.SubmissionBinaryLower.FourthAb47
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open ucP
open Polynomial ubl ubY ucB
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 770000
attribute [local irreducible] LY
set_option maxRecDepth 4900
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
private theorem nz (p:K[X]) (pn:p≠0):KT p≠0:=
 fun z=>pn ((IsFractionRing.injective K[X] E) (by simpa [KT] using z))
private noncomputable def support (u:G):Finset L:=
 (ratModel u).num.roots.toFinset∪(ratModel u).denom.roots.toFinset
private theorem ujZ (u:E) (un:u≠0) (s:Finset L) (h:support (ext u)⊆s):
  (∑ x∈s,ord x (ext u))=Mb u:=by
 rw[ujp _ _ (Finset.subset_union_left.trans h) (Finset.subset_union_right.trans h)]
 exact uec jK u un
private theorem Mn:KT LY≠0:=nz _ (fun z=>by
 have h:=udu
 rw[z,natDegree_zero] at h
 omega)
private theorem LC {F:Type*} [Field F] [CharP F 2] (p:F[X]) (pn:p≠0):
  ((uby.Px p).natDegree:ℤ)≤(p.natDegree:ℤ):=by
 have dv:uby.Px p∣p:=by
  let g:=EuclideanDomain.gcd p p.derivative
  have gd:g∣p:=EuclideanDomain.gcd_dvd_left _ _
  have gn:=ne_zero_of_dvd_ne_zero pn gd
  exact ⟨g,by rw[mul_comm];exact (EuclideanDomain.mul_div_cancel' gn gd).symm⟩
 exact Int.ofNat_le.mpr (Polynomial.natDegree_le_of_dvd dv pn)
private theorem Ls (D:Mt)
  (BT4:((D.gj 2).natDegree:ℤ)≤(D.Mg:ℤ)-5242874)
  (CjH:1000*((D.Mg:ℤ)-5242874)+1360*((D.n0+D.n1:ℕ):ℤ)<334947001+1053*(D.n3:ℤ))
  (Ac6:1000*((D.Mg:ℤ)-5242874)+1300*(2*(D.n0:ℤ)+(D.n1:ℤ))≤318958000+1197*(D.n3:ℤ))
  (pr:294334364934≤1000000*((D.Mg:ℤ)-5242874)+2438450*(D.n0:ℤ)+1219161*(D.n1:ℤ)
    -1153087*(D.n3:ℤ)-81240*((uby.Px (D.gj 2)).natDegree:ℤ)):
  ujH D:=by
 let t:ℤ:=(D.Mg:ℤ)-5242874
 let l:ℤ:=(D.n0+D.n1:ℕ)
 let z:ℤ:=(uby.Px (D.gj 2)).natDegree
 have za:z≤((D.gj 2).natDegree:ℤ):=LC _ D.ucc
 change ((D.gj 2).natDegree:ℤ)≤t at BT4
 unfold ujH
 by_cases heavy73:298003*1000000≤1000000*t+2478426*(D.n0:ℤ)+1239127*(D.n1:ℤ)-
   1147673*(D.n3:ℤ)-72576*z+22780*(ucu.sK D:ℤ)
 ·iterate 9 right
  exact Or.inl (Or.inl heavy73)
 push Not at heavy73
 by_cases pr7:296483*1000000≤1000000*t+2460846*(D.n0:ℤ)+1230349*(D.n1:ℤ)-1146553*(D.n3:ℤ)-75293*z+144*(ucu.sK D:ℤ)
 ·iterate 7 right
  exact .inl pr7
 push Not at pr7
 by_cases pr10:295767*1000000≤1000000*t+2434298*(D.n0:ℤ)+1217079*(D.n1:ℤ)-1122903*(D.n3:ℤ)-74742*z+31034*(ucu.sK D:ℤ)
 ·iterate 9 right
  left
  iterate 1 right
  exact .inl pr10
 push Not at pr10
 by_cases pr16:296003*1000000≤1000000*t+2446384*(D.n0:ℤ)+1223102*(D.n1:ℤ)-1143624*(D.n3:ℤ)-74742*z+147*(ucu.sK D:ℤ)
 ·iterate 9 right
  left
  iterate 7 right
  exact .inl pr16
 push Not at pr16
 iterate 16 right
 left
 refine ⟨?_,pr⟩
 intro actual73
 change 1000*t+1360*l<334947001+1053*(D.n3:ℤ) at CjH
 have K6:l=(D.n0:ℤ)+D.n1:=by simp[l]
 have n0:0≤(D.n0:ℤ):=by positivity
 have n1:0≤(D.n1:ℤ):=by positivity
 have n3:0≤(D.n3:ℤ):=by positivity
 change 0≤1787065694-t-3288*z-2770*(D.n0:ℤ)-2770*(D.n1:ℤ)-66*(D.n3:ℤ)-2770*(ucu.sK D:ℤ)
 linarith only[pr7,pr10,pr16,pr,n0,n3]
set_option maxHeartbeats 24000000 in
open uxW in
private theorem Lw (t a k e φ ε z v l n0 n1 ρ T u b ex:ℤ)
  (oY:4*ρ=2097152+4*T) (XC:(1048576+φ)-e= -u)
  (bc:b≤2*t-2) (ep:0≤ex)
  (y:1000000*t+2316888*n0+1158323*n1-1124016*v-98910*z+129*ex<287047*1000000)
  (x5:1000000*t+2284487*n0+1142110*n1-1125920*v-108072*z+117*ex<285002*1000000)
  (x8:1000000*t+2276421*n0+1138094*n1-1113172*v-105408*z+125*ex<285071*1000000)
  (KV:1000000*t+2418879*n0+1209322*n1-1118652*v-76475*z+30003*ex<294832*1000000)
  (KW:1000000*t+2434298*n0+1217079*n1-1122903*v-74742*z+31034*ex<295767*1000000)
  (LH:1000000*t+2137647*n0+1068663*n1-1070781*v-129025*z+104*ex<279377*1000000)
  (La:1000000*t+2446384*n0+1223102*n1-1143624*v-74742*z+147*ex<296003*1000000)
  (KL:1000000*t+2336795*n0+1168273*n1-1114047*v-90374*z+119*ex<289270*1000000)
  (flat:GSo t a k T l ε→FmX a φ k u ρ T b l n1 v z t ε)
  (bd:Bound a φ k u ρ T l n1 b z v (t+4*ε-a-2097156-4*T))
  (p:l=n0+n1) (K2:0≤n0) (K3:0≤n1) (vp:0≤v) (zp:0≤z)
  (za:z≤a) (BT4:a≤t) (K4:0≤ε) (US:k+ε+5≤2*t)
  (Ba9:2*φ+ε+3≤2*t) (Rlo:524288+4*v≤ρ+k+3*l)
  (Qw:2*a+4*ρ≤max k e)
  (cmp:e≤φ+t-4∨e≤2*φ+2*ε-2)
  (comb:2097152+2*φ+8*v+z≤2*e+2*k+8*l+a)
  (ABc:2097152+2*φ+8*v+n1≤2*e+2*k+8*l+a):
  294334364934≤1000000*t+2438450*n0+1219161*n1-1153087*v-81240*z∨
   (ex+3*v≤289412→ut2.Ha6 t n0 n1 v ex z):=by
 rcases le_max_iff.mp Qw with h|h
 ·rcases cmp with h1|h1<;>(left;linarith)
 rcases cmp with h1|h1
 ·(left;linarith only[p,K2,K3,vp,zp,za,BT4,K4,US,Ba9,Rlo,h,h1,comb,ABc])
 unfold Bound at bd
 dsimp only at bd
 rcases bd with w|(w|⟨w,fg,AMp⟩)|⟨eq,EZ0,(⟨w,AAO⟩|w)|w⟩
 ·(left;linarith only[p,K2,K3,zp,BT4,US,Ba9,Rlo,h,h1,comb,w,oY,XC])
 ·(left;linarith only[XC,ep,KL,p,K2,vp,za,BT4,US,Ba9,Rlo,comb,h,h1,w])
 ·by_cases ok:294334364934≤1000000*t+2438450*n0+1219161*n1-1153087*v-81240*z
  ·exact .inl ok
  right
  intro ec
  have neg:=lt_of_not_ge ok
  have gl:GSo t a k T l ε:=by
   unfold GSo
   rcases max_choice (t+4*ε-a-2097156) (7+4*T) with mx|mx<;>
    rw[mx]<;>linarith only[p,K2,K3,vp,zp,za,BT4,K4,US,Ba9,Rlo,h,h1,comb,ABc,y,ep,w,oY,XC,bc,ec,neg,x5,x8,KV]
  have lt:=flat gl
  unfold FmX at lt
  dsimp only at lt
  rcases lt with UZ|UZ
  ·unfold HT2 at UZ
   rcases UZ with e75|w75|f75
   ·exfalso;linarith only[p,K2,K3,vp,zp,za,BT4,K4,US,Ba9,Rlo,h,h1,comb,ABc,y,ep,w,oY,XC,bc,ec,neg,x5,x8,KV,KL,e75]
   ·exfalso
    rcases max_choice (t+4*ε-a-2097156-4*T) 15 with mx|mx<;>
     rw[mx] at w75<;>linarith only[p,K2,K3,vp,zp,za,BT4,K4,US,Ba9,Rlo,h,h1,comb,ABc,y,ep,w,oY,XC,bc,ec,neg,x5,x8,KV,w75]
   ·obtain ⟨f75,plus⟩:=f75
    exfalso
    unfold uxW.Data.HTz at plus
    rcases plus with s|s|s|s
    ·linarith only[oY,XC,ep,LH,p,K2,vp,BT4,US,Ba9,ABc,h,h1,w,f75,s]
    ·linarith only[XC,ep,LH,p,K2,vp,K4,US,Ba9,Rlo,ABc,h,h1,neg,s]
    ·rcases max_choice (t+4*ε-a-2097156-4*T) 31 with mx|mx<;>
      rw[mx] at s<;>linarith only[Rlo,BT4,comb,ep,f75,h,h1,US,XC,ABc,K2,p,Ba9,oY,s,x5,y,LH,zp]
    ·linarith only[Rlo,BT4,comb,ep,f75,h,h1,US,XC,ABc,K2,p,Ba9,oY,s,x5,y,LH,zp]
  obtain ⟨ap,ng,m78⟩:=UZ ⟨by linarith only[p,K2,K3,vp,zp,za,BT4,K4,US,Ba9,Rlo,h,h1,comb,ABc,y,ep,w,oY,XC,bc,ec,neg,x5,x8,KV],by linarith only[bc],by linarith only[p,K2,K3,vp,zp,za,BT4,K4,US,Ba9,Rlo,h,h1,comb,ABc,y,ep,w,oY,XC,bc,ec,neg,x5,x8,KV]⟩
  unfold HU2 at ng
  dsimp only at ng
  have L9:(2*ρ+2*a-(t+φ)≤2*a+4*(k+T)-2*ρ+4*(k+u)-4*n1+28*l-16*v)∨(φ+2*ρ+(k+u)-2*(k+T)≤2*(a+(k+T))+5*(k+u)+28*l-4*n1-20*v)∧uxW.Data.HT0 a φ k (k+T) (k+u) ρ l n1 z t:=by
   by_contra u77
   push Not at u77
   apply ng
   refine ⟨?_,?_,u77.1,?_,?_⟩
   ·linarith only[BT4,ap,comb,ep,h1,US,XC,K2,p,Ba9,oY,x8,y,zp]
   ·linarith only[Rlo,BT4,ep,h,h1,US,XC,K2,p,Ba9,oY,vp,w,La,za]
   ·linarith only[Rlo,BT4,comb,ep,h,h1,US,XC,K2,p,Ba9,oY,vp,KV,y]
   ·by_cases h77:2*(a+(k+T))+5*(k+u)+28*l-4*n1-20*v<φ+2*ρ+(k+u)-2*(k+T)
    ·exact .inl h77
    exact .inr (u77.2 (le_of_not_gt h77))
  specialize m78 (by linarith only[BT4,ap,comb,ep,h1,US,XC,K2,p,Ba9,oY,x8,y,zp])
    (by linarith only[Rlo,BT4,ep,h,h1,US,XC,K2,p,Ba9,oY,vp,w,La,za])
  unfold uxW.Data.HU3 at m78
  dsimp only at m78
  have high:ut2.GTO t n0 n1 v:=by
   unfold ut2.GTO
   by_cases hi:t<252000
   ·left
    constructor<;>rcases L9 with cg77|⟨cg77,_⟩<;>rcases m78 with q|q|q|q|q|q|q|q<;>
     linarith only[Rlo,BT4,cg77,comb,ep,h,h1,US,XC,K2,K3,p,Ba9,oY,vp,KV,KL,za,w,y,hi,La,zp,ap,K4,ABc,q,x8,x5,LH,neg,ec]
   right
   exact ⟨le_of_not_gt hi,by linarith only[ep,x8,KL,p,K2,vp,BT4,US,Ba9,Rlo,comb,h,h1]⟩
  have L8:0≤1007531176-1*t-2566*n0-2566*n1-344*v-2566*ex-3386*z:=by
   rcases m78 with q|q|q|q|q|q|q|q<;>
    linarith only[Rlo,BT4,comb,ep,h,h1,US,XC,K2,K3,p,Ba9,oY,vp,KV,KL,za,w,y,La,zp,ap,K4,ABc,q,x8,x5,LH,neg,ec]
  unfold ut2.Ha6
  refine ⟨high,L8,?_,?_,?_,?_,?_,?_⟩<;>rcases L9 with cg77|⟨cg77,_⟩<;>
    rcases m78 with q|q|q|q|q|q|q|q<;>
     linarith only[Rlo,BT4,cg77,comb,ep,h,h1,US,XC,K2,K3,p,Ba9,oY,vp,KV,KL,za,w,y,La,zp,ap,K4,ABc,q,x8,x5,LH,neg,ec,L8]
 ·(left;linarith only[p,K2,K3,vp,zp,za,BT4,US,Ba9,Rlo,h,h1,comb,ABc,y,ep,eq,EZ0,oY,XC,bc,w,AAO])
 ·rcases le_max_iff.mp w with r1|r1
  ·rcases le_max_iff.mp r1 with r2|r2
   ·(left;linarith only[p,K2,K3,vp,zp,za,BT4,US,Ba9,Rlo,h,h1,comb,ABc,y,ep,eq,EZ0,oY,XC,bc,r2])
   (left;linarith only[p,K2,K3,vp,zp,za,BT4,US,Ba9,Rlo,h,h1,comb,ABc,y,ep,eq,EZ0,oY,XC,bc,r2])
  (left;linarith only[p,K2,K3,vp,zp,za,BT4,US,Ba9,Rlo,h,h1,comb,ABc,y,ep,eq,EZ0,oY,XC,bc,r1])
 ·rcases le_max_iff.mp w with b1|b1
  ·rcases le_max_iff.mp b1 with b2|b2
   ·(left;linarith only[p,K2,K3,vp,zp,za,BT4,K4,US,Ba9,Rlo,h,h1,comb,ABc,y,ep,eq,EZ0,oY,XC,bc,b2])
   (left;linarith only[p,K2,K3,vp,zp,za,BT4,K4,US,Ba9,Rlo,h,h1,comb,ABc,y,ep,eq,EZ0,oY,XC,bc,b2])
  (left;linarith only[p,K2,K3,vp,zp,za,BT4,K4,US,Ba9,Rlo,h,h1,comb,ABc,y,ep,eq,EZ0,oY,XC,bc,b1])
theorem SEJ {D:Mt}
  (s:Ra D) (p0:s.P0≠0)
  (p q r:K[X]) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (On:ABB (udN D)≠0)
  (qd:q.derivative=0) (prod:umN D q=0)
  (R T:E) (Tn:T≠0) (norm:(D.f1.map KT).eval (iV s)/KT (D.gj 2)=
   (KT LY)^3*R^4+(KT LY)^4*T^4)
  (width:D.Mg+1-5*wY+2*(D.n0+D.n1)<531403)
  (CjH:1000*((D.Mg:ℤ)-5242874)+1360*((D.n0+D.n1:ℕ):ℤ)<334947001+1053*(D.n3:ℤ))
  (Ac6:1000*((D.Mg:ℤ)-5242874)+1300*(2*(D.n0:ℤ)+(D.n1:ℤ))≤318958000+1197*(D.n3:ℤ))
  (Kw:∀ i,D.k i≤3)
  (ADn:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0∨
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0):
  ujH D:=by
 let t:ℤ:=(D.Mg:ℤ)-5242874
 let l:ℤ:=(D.n0+D.n1:ℕ)
 let a:ℤ:=(D.gj 2).natDegree
 let Kd:=udG p q r
 let k:=Mb Kd
 let AS6:=KT q*ud5 s q r
 let e:=Mb AS6
 let ε:=max 0 (Mb (iV s)-wY)
 let φ:=Mb (ABB (udN D))
 let ρ:=Mb R
 have bn:D.gj 1≠0:=fun z=>p0 (ICp s z)
 have w0:5242874≤D.Mg:=by
  have h:=D.ARc
  change 5242875≤D.Mg+1 at h
  omega
 have w:(wY:ℤ)=1048575:=by decide
 have CE8:=utm bn q qn q2 width On
 have uN:=ukT s p0 q r q2 r2
 have kN:Kd≠0:=ukF s p q r p2 q2 r2
 have EN:AS6≠0:=mul_ne_zero (nz _ qn) uN
 have Ba9:2*φ+ε+3≤2*t:=by
  have u:=u2V s 2 1 q qn q2
  change 2*(q.natDegree:ℤ)+ε≤2*(D.Mg:ℤ)+1-2*(2:ℤ)*wY-2*(1:ℤ)*wY-2*wY at u
  change (q.natDegree:ℤ)=1048576+φ at CE8
  unfold t
  omega
 have US:k+ε+5≤2*t:=by
  have h:=u4z s kN p2 q2 r2
  change k+ε+5≤2*((D.Mg:ℤ)+1-5242875) at h
  unfold t
  omega
 have BT4:a≤t:=by
  have e:=D.uh3 2
  change (D.gj 2).natDegree≤D.Mg+1-5242875 at e
  unfold a t
  omega
 have ⟨Rn,oY,Rlo⟩:=uxW.SEE s p0 bn p q r qn p2 q2 r2 R T Tn norm Kw CjH
 have HmE:524288+4*(D.n3:ℤ)≤ρ+k+3*l:=Rlo
 have XC:(1048576+φ)-e= -Mb (ud5 s q r):=by
  unfold e AS6
  rw[uc8 (nz _ qn) uN,AAJ,CE8]
  ring
 have CJh:=H9Y s r r2
 have cmp:=G3P s q r qn uN CE8 CJh
 have polar:=SSq s p q r p2 q2 r2 R T Rn norm
 let u:=ud5 s q r
 let XY:=KT (D.gj 2)
 let ADK:=((D.gj 2).map jK).roots.toFinset
 let set:=(support (ext Kd) ∪ support (ext u)) ∪
   (support (ext XY) ∪ (ADK ∪ (uqV D∪ui8 D)))
 have ks:=ujZ Kd kN set (Finset.subset_union_left.trans Finset.subset_union_left)
 have us:=ujZ u uN set (Finset.subset_union_right.trans Finset.subset_union_left)
 have ca:support (ext XY)⊆set:=Finset.subset_union_left.trans Finset.subset_union_right
 have co:ADK ∪ (uqV D∪ui8 D)⊆set:=Finset.subset_union_right.trans Finset.subset_union_right
 have three:=u8w D Kw set ((Finset.subset_union_left.trans Finset.subset_union_right).trans co)
 have one:=urE D set ((Finset.subset_union_right.trans Finset.subset_union_right).trans co)
 have slots:=umP D set
 have Ay7:=ujZ XY (nz _ D.ucc) set ca
 have BbB:(∑ x∈set,ord x (ext XY))=((D.gj 2).natDegree:ℤ):=by
  dsimp only[XY] at Ay7
  rw[AAJ] at Ay7
  exact Ay7
 let z:ℤ:=(uby.Px (D.gj 2)).natDegree
 let odd (x:L):=ord x (ext XY)%2
 have Ar7:(∑ x∈set,odd x)=z:=by
  have h:=unq jK (D.gj 2) D.ucc set
   (Finset.subset_union_left.trans co)
  unfold z
  rw[h,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  dsimp only[odd,XY]
  rw[ucj];omega
 have row (x:L) (_:x∈set):
   8*uk3 D x+odd x≤2*ord x (ext Kd)+2*ord x (ext u)+
    8*oM D x+ord x (ext XY):=by
  let J:=ext (ukS s p q)
  let i:=oM D x
  have al:2*max 0 (-ord x J)≤ord x (ext XY)-odd x+2*i:=
   JnH s bn p q r qn p2 q2 r2 On qd prod R T norm Kw x
  have aa:0≤ord x (ext XY):=by unfold XY;rw[ucj];positivity
  have ii:i=0∨i=1:=by unfold i oM;split<;>simp
  change 8*uk3 D x+odd x≤2*ord x (ext Kd)+2*ord x (ext u)+8*i+ord x (ext XY)
  by_cases tr:x∈uqV D
  ·have ht:uk3 D x=1:=if_pos tr
   have h:4≤ord x (ext Kd)+max 0 (-ord x J)+ord x (ext u):=
    Mv5 s p0 bn p q r qn p2 q2 r2 Kw ADn x tr
   clear * - al ii ht h
   omega
  have ht:uk3 D x=0:=if_neg tr
  have h: -4*i≤ord x (ext Kd)+max 0 (-ord x J)+ord x (ext u):=
   (Jpl s p0 bn p q r qn p2 q2 r2 R T Tn norm Kw x).1
  rcases ii with i0|i1
  ·clear * - al h i0 ht
   omega
  by_cases jp:ord x J<0
  ·have h': -3≤ord x (ext Kd)+(-ord x J)+ord x (ext u):=
    Jhu s p0 p q r qn p2 q2 r2 x i1 jp
   clear * - al h' i1 jp ht
   omega
  ·clear * - h aa ht jp i1
   unfold odd at*
   omega
 have Azr (x:L) (hx:x∈set):
   8*uk3 D x+uem D x≤2*ord x (ext Kd)+2*ord x (ext u)+
    8*oM D x+ord x (ext XY):=by
  by_cases is1:uem D x=1
  swap
  ·have h:=row x hx
   unfold odd at h
   clear * - h is1
   have z:uem D x=0:=by
    unfold uem at is1 ⊢
    by_cases v:x∈ui8 D
    ·rw[if_pos v] at is1;exact (is1 rfl).elim
    exact if_neg v
   omega
  have i:oM D x=1:=by
   have h:=(u0v D x).2
   rw[is1] at h
   clear * - h
   unfold oM at h ⊢
   by_cases v:x∈uxJ D
   ·exact if_pos v
   rw[if_neg v] at h;omega
  have zero:uk3 D x=0:=by
   clear * - is1
   unfold uem at is1
   unfold uk3
   split
   ·rename_i tr
    obtain ⟨j,hj,ej⟩:=Finset.mem_map.mp tr
    obtain ⟨h,hh,eh⟩:=Finset.mem_map.mp (show x∈ui8 D from by by_contra h;rw[if_neg h] at is1;omega)
    have eq:=BinaryIRSProfile.domain.injective ((jK).injective (ej.trans eh.symm))
    have t:D.k j=3:=(Finset.mem_filter.mp hj).2
    have s1:D.k h=1:=(Finset.mem_filter.mp hh).2
    rw[eq] at t
    omega
   rfl
  have al:=JnH s bn p q r qn p2 q2 r2 On qd prod R T norm Kw x
  have v:=(uxW.MyJ s p0 p q r qn p2 q2 r2 x i is1 R T norm Kw (by clear * - al i;dsimp only at al;omega)).1
  rw[zero,is1,i]
  exact (by simpa only [mul_zero,zero_add,mul_one,Kd,u,XY] using v)
 have K7:=Finset.sum_le_sum Azr
 simp only[Finset.sum_add_distrib,←Finset.mul_sum,ks,us,BbB,one,three] at K7
 change 8*(D.n3:ℤ)+(D.n1:ℤ)≤2*k+2*Mb u+8*(∑ x∈set,oM D x)+a at K7
 have K5:=Finset.sum_le_sum row
 simp only[Finset.sum_add_distrib,←Finset.mul_sum,ks,us,BbB,Ar7,three] at K5
 change 8*(D.n3:ℤ)+z≤2*k+2*Mb u+8*(∑ x∈set,oM D x)+a at K5
 have combo:2097152+2*φ+8*(D.n3:ℤ)+z≤2*e+2*k+8*l+a:=by
  change (∑ x∈set,oM D x)≤l at slots
  change (1048576+φ)-e= -Mb u at XC
  linarith only[K5,slots,XC]
 have Lg:2097152+2*φ+8*(D.n3:ℤ)+D.n1≤2*e+2*k+8*l+a:=by
  change (∑ x∈set,oM D x)≤l at slots
  change (1048576+φ)-e= -Mb u at XC
  linarith only[K7,slots,XC]
 by_contra no
 have y:1000000*t+2316888*(D.n0:ℤ)+1158323*(D.n1:ℤ)-1124016*(D.n3:ℤ)-98910*z+
    129*(ucu.sK D:ℤ)<287047*1000000:=by
  apply lt_of_not_ge;intro KG;apply no
  unfold ujH
  iterate 6 right
  exact .inl KG
 have x5:1000000*t+2284487*(D.n0:ℤ)+1142110*(D.n1:ℤ)-1125920*(D.n3:ℤ)-108072*z+117*(ucu.sK D:ℤ)<285002*1000000:=by
  apply lt_of_not_ge;intro KG;apply no
  unfold ujH
  iterate 5 right
  exact .inl KG
 have x8:1000000*t+2276421*(D.n0:ℤ)+1138094*(D.n1:ℤ)-1113172*(D.n3:ℤ)-105408*z+125*(ucu.sK D:ℤ)<285071*1000000:=by
  apply lt_of_not_ge;intro KG;apply no
  unfold ujH
  iterate 8 right
  exact .inl KG
 have KV:1000000*t+2418879*(D.n0:ℤ)+1209322*(D.n1:ℤ)-1118652*(D.n3:ℤ)-76475*z+30003*(ucu.sK D:ℤ)<294832*1000000:=by
  apply lt_of_not_ge;intro KG;apply no
  unfold ujH
  iterate 9 right
  left
  iterate 9 right
  exact .inl KG
 have KW:1000000*t+2434298*(D.n0:ℤ)+1217079*(D.n1:ℤ)-1122903*(D.n3:ℤ)-74742*z+31034*(ucu.sK D:ℤ)<295767*1000000:=by
  apply lt_of_not_ge;intro KG;apply no
  unfold ujH
  iterate 9 right
  left
  iterate 1 right
  exact .inl KG
 have LH:1000000*t+2137647*(D.n0:ℤ)+1068663*(D.n1:ℤ)-1070781*(D.n3:ℤ)-129025*z+104*(ucu.sK D:ℤ)<279377*1000000:=by
  apply lt_of_not_ge;intro KG;apply no
  unfold ujH
  iterate 9 right
  left
  iterate 2 right
  exact .inl KG
 have La:1000000*t+2446384*(D.n0:ℤ)+1223102*(D.n1:ℤ)-1143624*(D.n3:ℤ)-74742*z+147*(ucu.sK D:ℤ)<296003*1000000:=by
  apply lt_of_not_ge;intro KG;apply no
  unfold ujH
  iterate 9 right
  left
  iterate 7 right
  exact .inl KG
 have KL:1000000*t+2336795*(D.n0:ℤ)+1168273*(D.n1:ℤ)-1114047*(D.n3:ℤ)-90374*z+119*(ucu.sK D:ℤ)<289270*1000000:=by
  apply lt_of_not_ge;intro KG;apply no
  unfold ujH
  iterate 9 right
  left
  iterate 10 right
  exact KG
 obtain ⟨bound,gate75⟩:=uxW.SSO s p0 p q r qn p2 q2 r2 On qd prod R T Tn norm Kw Rn ADn
 have K6:l=(D.n0:ℤ)+D.n1:=by simp[l]
 rw[←K6] at bound
 have pr:=Lw t a k e φ ε z D.n3 l D.n0 D.n1 ρ _ _ _ _ oY XC
  (G3J bn) (by exact Int.ofNat_nonneg _) y x5 x8 KV KW LH La KL gate75 bound K6
  (by positivity) (by positivity) (by positivity) (by unfold z;positivity)
  (LC _ D.ucc) BT4 (le_max_left _ _) US Ba9 HmE polar cmp combo Lg
 rcases pr with pr|FLe
 ·exact no (Ls D BT4 CjH Ac6 pr)
 apply no
 unfold ujH
 iterate 16 right
 right
 exact FLe
end ProximityPrize.SubmissionBinaryLower.ubQ
namespace ProximityPrize.SubmissionBinaryLower.ujB
open Polynomial ubl ubY ubQ ucb
open ucB ucP ucZ
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6500
section GenericOddOrder
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
local notation "ι" => (algebraMap F[X] E)
theorem RiJ (x:F) {f:E} (fn:f≠0) (A1z:ord x f % 2≠0):
  ABB f≠0∧ord x (ABB f)=ord x f/2:=by
 let U:=ABB f
 let ev:=Bav f
 have un:U≠0:=by
  intro z
  have hf:f=ev^2:=by
   have h:=utC f
   change f=ev^2+ι (Polynomial.X:F[X])*U^2 at h
   rw[z,zero_pow (by decide:(2:ℕ)≠0),mul_zero,add_zero] at h
   exact h
  have Lx:ev≠0:=fun e=>fn (by rw[hf,e,zero_pow (by decide:(2:ℕ)≠0)])
  have ho:ord x f=2*ord x ev:=by rw[hf,Vj x Lx 2];norm_num
  omega
 refine ⟨un,?_⟩
 let s:F:=(frobeniusEquiv F 2).symm x
 have hs:s^2=x:=by
  have h:=frobenius_apply_frobeniusEquiv_symm F 2 x
  rw[frobenius_def] at h
  exact h
 let ByY:E:=ev+ι (Polynomial.C s)*U
 let Xx:F[X]:=Polynomial.X-Polynomial.C x
 have Lo:Xx≠0:=Polynomial.X_sub_C_ne_zero x
 have LR:ord x (ι Xx)=1:=by
  rw[AKm]
  change (Polynomial.rootMultiplicity x (Polynomial.X-Polynomial.C x):ℤ)=1
  rw[Polynomial.rootMultiplicity_X_sub_C]
  simp
 have L6:ι Xx≠0:=fun z=>Lo
  ((IsFractionRing.injective F[X] E) (by simpa using z))
 let At8:E:=ι Xx*U^2
 have L5:At8≠0:=mul_ne_zero L6 (pow_ne_zero 2 un)
 have Kj:ord x At8=1+2*ord x U:=by
  rw[Tp x L6 (pow_ne_zero 2 un),LR,Vj x un 2];norm_num
 have LL:(Polynomial.X:F[X])=Xx+Polynomial.C s^2:=by
  dsimp only[Xx]
  rw[← Polynomial.C_pow,hs]
  ring
 have FKK:f=ByY^2+At8:=by
  have h:=utC f
  change f=ev^2+ι (Polynomial.X:F[X])*U^2 at h
  rw[LL,map_add,map_pow] at h
  have hsq:ByY^2=ev^2+(ι (Polynomial.C s))^2*U^2:=by
   dsimp only[ByY]
   rw[add_pow_char _ _ 2,mul_pow]
  dsimp only[At8]
  linear_combination h-hsq
 change ord x U=ord x f/2
 by_cases hE:ByY=0
 ·have M5:f=At8:=by rw[FKK,hE,zero_pow (by decide:(2:ℕ)≠0),zero_add]
  rw[M5,Kj]
  omega
 ·have L7:ByY^2≠0:=pow_ne_zero 2 hE
  have LP:ord x (ByY^2)=2*ord x ByY:=by rw[Vj x hE 2];norm_num
  rcases lt_or_gt_of_ne (show ord x (ByY^2)≠ord x At8 by omega) with hlt | hgt
  ·have ha:=(uiJ x L7 L5 hlt).2
   rw[← FKK,LP] at ha
   omega
  ·have ha:=(uiJ x L5 L7 hgt).2
   rw[add_comm,← FKK,Kj] at ha
   omega
theorem RiK (x:F) {f V P Q yn yd nu gamma G:E}
  (fn:f≠0) (pn:P≠0) (qn:Q≠0) (gn:gamma≠0) (Gn:G≠0)
  (g0:ord x gamma=0) (dy:0≤ord x yd)
  (Peq:P=ABB f*yn^2+V*yd^2)
  (Qeq:Q=gamma^2*V+nu^2*ABB f)
  (K8:G=gamma*yn+nu*yd)
  (A1z:ord x f % 2≠0):
  min (ord x P) (ord x Q)≤ord x f/2+2*ord x G:=by
 obtain ⟨un,hu⟩:=RiJ x fn A1z
 have hid:ABB f*G^2=gamma^2*P+yd^2*Q:=by
  rw[Peq,Qeq,K8,add_pow_char _ _ 2,mul_pow,mul_pow]
  linear_combination -(gamma^2*V*yd^2)*CharTwo.two_eq_zero (R:=E)
 have Ln:ABB f*G^2≠0:=mul_ne_zero un (pow_ne_zero 2 Gn)
 have h1:gamma^2*P=0∨ord x P≤ord x (gamma^2*P):=by
  right
  rw[Tp x (pow_ne_zero 2 gn) pn,Vj x gn,g0]
  omega
 have h2:yd^2*Q=0∨ord x Q≤ord x (yd^2*Q):=by
  by_cases hyn:yd=0
  ·left;rw[hyn,zero_pow (by decide:(2:ℕ)≠0),zero_mul]
  ·right
   rw[Tp x (pow_ne_zero 2 hyn) qn,Vj x hyn]
   omega
 have hlo:=uhn x (hid ▸ Ln) h1 h2
 rw[← hid,Tp x un (pow_ne_zero 2 Gn),Vj x Gn,hu] at hlo
 exact hlo
end GenericOddOrder
section Scalar311
end Scalar311
section NativeGlobal311
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
local notation (priority := high) "X" => Polynomial.X
attribute [local irreducible] LY
private theorem nz (p:K[X]) (pn:p≠0):KT p≠0:=
 fun z=>pn ((IsFractionRing.injective K[X] E) (by simpa [KT] using z))
theorem SSn {D:Mt} {s:Ra D}
  {p q:K[X]} {R T:E} (A:Ym s p q R T)
  (qn:q≠0) (Cn:A.Bjj≠0) (x:L)
  (A1z:ord x (ext A.Ow.next) % 2≠0):
  min (ord x (ext A.P)) (ord x (ext A.Q))≤
   ord x (ext A.Ow.next)/2+2*ord x (ext (KT A.G)):=by
 let V:=Bav A.Ow.next+KT (C A.eta)*KT (X:K[X])*ABB A.Ow.next
 let f:=ext A.Ow.next
 let v:=ext V
 let γ:=ext (KT (C A.gamma))
 let y:=ext (KT A.Ow.num)
 let d:=ext (KT A.Ow.den)
 let nu:=ext (KT A.nu)
 let g:=ext (KT A.G)
 have fn:f≠0:=(_root_.map_ne_zero ext).mpr A.Ow.next_ne
 obtain ⟨pn,Qn,_,_,_,_⟩:=A.Mw0 Cn x
 have gn:γ≠0:=(_root_.map_ne_zero ext).mpr (nz _ (C_ne_zero.mpr A.AoP))
 have go:ord x γ=0:=uiZ x _
 have dy:0≤ord x d:=by rw[ucj];positivity
 have qN:ext (KT q)≠0:=(_root_.map_ne_zero ext).mpr (nz _ qn)
 have Lq:A.G=C A.gamma*A.Ow.num+A.nu*A.Ow.den:=by
  unfold Ym.G Brl;exact add_comm _ _
 have Gn:g≠0:=by
  intro z
  have hq:ext (KT q)=f*g^2:=by
   have hw:KT q=A.Ow.next*(KT A.G)^2:=A.Ow.tX
   simpa only [f,g,map_mul,map_pow] using congrArg ext hw
  rw[z,zero_pow (by decide:(2:ℕ)≠0),mul_zero] at hq
  exact qN hq
 have Peq:ext A.P=ABB f*y^2+v*d^2:=by
  have h:A.P=ABB A.Ow.next*(KT A.Ow.num)^2+V*(KT A.Ow.den)^2:=
   ICw _ _ _ _
  rw[h,map_add,map_mul,map_mul,map_pow,map_pow]
  change ext (ABB A.Ow.next)*y^2+v*d^2=_
  rw[← uts]
 have Qeq:ext A.Q=γ^2*v+nu^2*ABB f:=by
  have h:A.Q=(KT (C A.gamma))^2*V+(KT A.nu)^2*ABB A.Ow.next:=
   G1W A.loc A.Ow.next
  rw[h,map_add,map_mul,map_mul,map_pow,map_pow]
  change γ^2*v+nu^2*ext (ABB A.Ow.next)=_
  rw[← uts]
 have K8:g=γ*y+nu*d:=by
  simpa only [g,γ,y,nu,d,map_add,map_mul] using congrArg (fun u=>ext (KT u)) Lq
 exact RiK x fn pn Qn gn Gn go dy Peq Qeq K8 A1z
end NativeGlobal311
end ProximityPrize.SubmissionBinaryLower.ujB
namespace ProximityPrize.SubmissionBinaryLower.uxZ
open Polynomial ubl ubY ubQ ucb
open ucB ucP ucZ
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6500
section NativeGlobal311
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
local notation (priority := high) "X" => Polynomial.X
attribute [local irreducible] LY
private theorem nz (p:K[X]) (pn:p≠0):KT p≠0:=
 fun z=>pn ((IsFractionRing.injective K[X] E) (by simpa [KT] using z))
private theorem Mn:KT LY≠0:=nz _ (fun z=>by
 have h:=udu
 rw[z,natDegree_zero] at h
 omega)
private theorem LI {a b Q M k u V:G} (x:L) (e m i c:ℤ)
  (bn:b≠0) (me:ord x M=e) (site:i=0∨i=1) (cs:c=0∨c=1)
  (a0:0≤ord x a) (bH: -i≤ord x b-e)
  (ab:ord x a+ord x b=ord x M+2*ord x Q)
  (m0:0≤m) (mC:m+4*c≤2*ord x Q)
  (kC:2*((m+1)/2)-2*i+4*c≤ord x k)
  (uC: -ord x u≤max 0 (2*m-ord x Q)+2*i)
  (deep:0<m→V≠0∧ord x V=e-i-m)
  (bd:Ou (b*V)=0∨2*(e-i)≤ord x (Ou (b*V))):
  6*c≤ord x k+ord x u+ord x Q+4*i∧
   5*c+ord x a%2≤ord x k+ord x u+ord x Q+5*i∧
   6*c≤ord x u+3*ord x Q+2*i∧
   5*c+ord x a%2≤ord x u+3*ord x Q+3*i:=by
 have h:6*c≤ord x k+ord x u+ord x Q+4*i:=by
  clear * - mC kC uC m0 cs; omega
 have BNz:6*c≤ord x u+3*ord x Q+2*i:=by
  clear * - mC uC m0 cs; omega
 have impossible (ii:i=0) (ao:ord x a%2=1) (mm:m=2*ord x Q) (mp:0<m):False:=by
  obtain ⟨vn,vo⟩:=deep mp
  have bv:ord x (b*V)=2*e-ord x a:=by
   rw[Tp x bn vn]
   linarith only[ii,mm,vo,ab,me]
  obtain ⟨nd,od⟩:=uq2 x (mul_ne_zero bn vn)
   (by clear * - ao bv; omega)
  have cb:=bd.resolve_left nd
  clear * - cb od ii a0 bv; omega
 have AOM:¬ (i=0∧ord x a%2=1∧m=2*ord x Q∧0<m):=fun h=>impossible h.1 h.2.1 h.2.2.1 h.2.2.2
 refine ⟨h,?_,BNz,?_⟩
 ·clear * - mC kC uC m0 cs site h ab me a0 bH AOM; omega
 ·clear * - mC uC m0 cs site BNz ab me a0 bH AOM; omega
private theorem K9 {a b Q M k u V:G} (x:L) (e m i c:ℤ)
  (an:a≠0) (bn:b≠0) (qn:Q≠0)
  (site:i=0∨i=1) (cs:c=0∨c=1) (ec:c=0∧e=i∨e=1∧i=0)
  (me:ord x M=e) (bH:e-i+2*c≤ord x b)
  (ab:ord x a+ord x b=ord x M+2*ord x Q)
  (m0:0≤m) (mC:m+4*c≤2*ord x Q)
  (kC:2*((m+1)/2)-2*i+4*c≤ord x k)
  (uC:-ord x u≤max 0 (2*m-ord x Q)+2*i)
  (deep:0<m→V≠0∧ord x V=e-i-m)
  (identity:Q^2*V=a*Ou (b*V)+b*Ou (a*V))
  (ad:Ou (a*V)=0∨2*c≤ord x (Ou (a*V)))
  (bd:Ou (b*V)=0∨2*(e-i)+2*c≤ord x (Ou (b*V))):
  let delta:=ord x u+3*ord x Q+2*i-6*c
  4*c-2*i≤ord x k∧2*c≤ord x Q∧ord x a≤2*ord x Q+i-2*c∧
  (2*ord x Q≤delta+4*c∨2*ord x Q-ord x a≤delta/2+c∨ord x a≤delta/2):=by
 dsimp only
 refine ⟨by omega,by omega,by omega,?_⟩
 let delta:=ord x u+3*ord x Q+2*i-6*c
 by_cases small:2*ord x Q≤delta+4*c
 ·exact Or.inl small
 right
 have dp:0≤delta:=by unfold delta;clear * - m0 mC uC cs;omega
 have Bk7:0<m:=by unfold delta at small;clear * - small uC m0 mC cs;omega
 have mlo:2*ord x Q-3*c-delta/2≤m:=by
  unfold delta at small ⊢
  clear * - small uC m0 mC cs
  omega
 obtain ⟨vn,vo⟩:=deep Bk7
 have qv:Q^2*V≠0:=mul_ne_zero (pow_ne_zero _ qn) vn
 have low:min (ord x a+2*(e-i)+2*c) (ord x b+2*c)≤ord x (Q^2*V):=by
  by_cases az:Ou (a*V)=0
  ·have bz:Ou (b*V)≠0:=by
    intro bz
    rw[identity,az,bz,mul_zero,mul_zero,zero_add] at qv
    exact qv rfl
   rw[identity,az,mul_zero,add_zero,Tp x an bz]
   exact (min_le_left _ _).trans (by linarith only[bd.resolve_left bz])
  by_cases bz:Ou (b*V)=0
  ·rw[identity,bz,mul_zero,zero_add,Tp x bn az]
   exact (min_le_right _ _).trans (by linarith only[ad.resolve_left az])
  have tri:=ulG x (mul_ne_zero an bz) (mul_ne_zero bn az) (identity ▸ qv)
  rw[Tp x an bz,Tp x bn az] at tri
  rw[identity]
  exact (min_le_min (by linarith only[bd.resolve_left bz]) (by linarith only[ad.resolve_left az])).trans tri
 rw[Tp x (pow_ne_zero _ qn) vn,Vj x qn,vo] at low
 have mm:=min_choice (ord x a+2*(e-i)+2*c) (ord x b+2*c)
 change 2*ord x Q-ord x a≤delta/2+c∨ord x a≤delta/2
 rcases mm with mm|mm<;>rw[mm] at low<;>rcases ec with hc|hc<;>omega

theorem LH3 {D:Mt} {s:Ra D} {p q r:K[X]}
  (d:EpO s p q r) (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0)
  (p2:p ^ 2=(D.gj 2*D.gj 0).derivative)
  (q2:q ^ 2=(D.gj 2*D.gj 1).derivative) (r2:r ^ 2=(D.gj 1*D.gj 0).derivative)
  (Kw:∀ i,D.k i≤3)
  (ADn:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0∨
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) (x:L):
  let k:=ext (udG p q r)
  let u:=ext (ud5 s q r)
  let Q:=ext (KT q)
  let a:=ext (KT (D.gj 2))
  let i:=oM D x
  let c:=udQ D x
  (6*c≤ord x k+ord x u+ord x Q+4*i∧
   5*c+ord x a%2≤ord x k+ord x u+ord x Q+5*i∧
   6*c≤ord x u+3*ord x Q+2*i∧
   5*c+ord x a%2≤ord x u+3*ord x Q+3*i)∧
  (let delta:=ord x u+3*ord x Q+2*i-6*c
   4*c-2*i≤ord x k∧2*c≤ord x Q∧ord x a≤2*ord x Q+i-2*c∧
   (2*ord x Q≤delta+4*c∨2*ord x Q-ord x a≤delta/2+c∨ord x a≤delta/2)):=by
 let a:=ext (KT (D.gj 2))
 let b:=ext (KT (D.gj 1))
 let M:=ext (KT LY)
 let v:=ext (iV s)
 let lN:=ext (KT p)
 let AL8:=ext (KT q)
 let APc:=ext (KT r)
 let k:=ext (udG p q r)
 let u:=ext (ud5 s q r)
 let A3g:=oM D x
 let AF5:=udQ D x
 have aN:a≠0:=(_root_.map_ne_zero ext).mpr (nz _ D.ucc)
 have bN:b≠0:=(_root_.map_ne_zero ext).mpr (nz _ bn)
 have mN:M≠0:=(_root_.map_ne_zero ext).mpr Mn
 have qN:AL8≠0:=(_root_.map_ne_zero ext).mpr (nz _ qn)
 have kN:k≠0:=(_root_.map_ne_zero ext).mpr (ukF s p q r p2 q2 r2)
 have uN:u≠0:=(_root_.map_ne_zero ext).mpr (ukT s p0 q r q2 r2)
 let l:=ext (KT (C (LY.coeff 1)))
 have ln:l≠0:=(_root_.map_ne_zero ext).mpr (nz _ (C_ne_zero.mpr ue4.2.1))
 have lc:ord x l=0:=uiZ x _
 have ab:l*(a*b)=M*AL8^2:=by
  simpa only [l,a,b,M,AL8,map_mul,map_pow] using congrArg (fun z=>ext (KT z)) d.HUt
 have DFb:=congrArg (ord x) ab
 rw[Tp x ln (mul_ne_zero aN bN),lc,zero_add,Tp x aN bN,
  Tp x mN (pow_ne_zero 2 qN),Vj x qN] at DFb
 change ord x a+ord x b=ord x M+2*ord x AL8 at DFb
 have cs:AF5=0∨AF5=1:=by unfold AF5 udQ;split<;>simp
 have det:M ^ 2*k=lN ^ 2+AL8*APc:=by
  have h:(KT LY) ^ 2*udG p q r=(KT p) ^ 2+KT q*KT r:=by
   unfold udG
   rw[mul_comm ((KT LY) ^ 2),div_mul_cancel₀ _ (pow_ne_zero _ Mn)]
  simpa only [M,k,lN,AL8,APc,map_mul,map_pow,map_add] using congrArg ext h
 have quo:M ^ 2*u=APc+AL8*v ^ 2:=by
  have h:(KT LY) ^ 2*ud5 s q r=KT r+KT q*(iV s) ^ 2:=by
   unfold ud5
   rw[mul_comm ((KT LY) ^ 2),div_mul_cancel₀ _ (pow_ne_zero _ Mn)]
  simpa only [M,u,APc,AL8,v,map_mul,map_pow,map_add] using congrArg ext h
 have poll (p:K[X]):0≤ord x (ext (KT p)):=by rw[ucj];positivity
 have a0:0≤ord x a:=poll _
 have b0:0≤ord x b:=poll _
 let shiftedV (y:K):=ext (iV s+KT (C y))
 have did (y:K):AL8^2*shiftedV y=
     a*Ou (b*shiftedV y)+b*Ou (a*shiftedV y):=by
  simpa only [AL8,a,b,shiftedV,map_mul,map_add,map_pow,← uh8] using
    congrArg ext (IEd s q q2 y)
 let shiftedP (y:K):=ext (KT (p+q*C y))
 let shiftedR (y:K):=ext (KT (r+q*(C y) ^ 2))
 have off (e:ℤ) (me:ord x M=e) (low:A3g=e) (site:e=0∨e=1) (AFp:AF5=0):
   (6*AF5≤ord x k+ord x u+ord x AL8+4*A3g∧
   5*AF5+ord x a%2≤ord x k+ord x u+ord x AL8+5*A3g∧
   6*AF5≤ord x u+3*ord x AL8+2*A3g∧
   5*AF5+ord x a%2≤ord x u+3*ord x AL8+3*A3g)∧
   (let delta:=ord x u+3*ord x AL8+2*A3g-6*AF5
    4*AF5-2*A3g≤ord x k∧2*AF5≤ord x AL8∧ord x a≤2*ord x AL8+A3g-2*AF5∧
    (2*ord x AL8≤delta+4*AF5∨2*ord x AL8-ord x a≤delta/2+AF5∨ord x a≤delta/2)):=by
  have Pv:0≤ord x (lN ^ 2*v):=umt s 2 0 p p2 x
  have Qv:0≤ord x (AL8 ^ 2*v):=umt s 2 1 q q2 x
  have Bv:0≤ord x (APc ^ 2*v):=umt s 1 0 r r2 x
  obtain ⟨m,m0,mC,kC,uC,_,_,deep⟩:=Jiu (p:=lN) (q:=AL8) (r:=APc) (V:=v)
   (M:=M) (k:=k) (U:=u) x qN mN kN uN det quo e me (poll _) (poll _) (poll _) Pv Qv Bv
  have bd:=u1m s 1 x
  have ad:=u1m s 2 x
  have hd:=did 0
  rw[show shiftedV 0=v from by simp[shiftedV,v]] at hd
  rw[AFp,low]
  refine ⟨LI (a:=a) (Q:=AL8) (k:=k) (u:=u) (V:=v) x e m e 0
   bN me site (Or.inl rfl) a0 (by linarith only[b0]) DFb m0
   (by simpa using mC) (by simpa using kC) uC
   (by simpa only [sub_self,zero_sub] using deep) (Or.inr (by rw[sub_self,mul_zero];exact bd)),?_⟩
  exact K9 x e m e 0 aN bN qN site (Or.inl rfl) (Or.inl ⟨rfl,rfl⟩)
   me (by simpa using b0) DFb m0 (by simpa using mC) (by simpa using kC) uC (by simpa only [sub_self,zero_sub] using deep) hd
   (Or.inr (by simpa only [mul_zero] using ad)) (Or.inr (by simpa only [sub_self,mul_zero,zero_add] using bd))
 by_cases loc:∃ j:I,x=jK (BinaryIRSProfile.domain j)
 ·obtain ⟨j,ix⟩:=loc
  have me:ord x M=1:=ulo x ⟨j,ix⟩
  have cr:=upg D j x ix
  by_cases hi:2≤D.k j
  ·have low:A3g=0:=by
    unfold A3g oM
    apply if_neg
    intro hx
    obtain ⟨i,mi,h⟩:=Finset.mem_map.mp hx
    change jK (BinaryIRSProfile.domain i)=x at h
    have ij:=BinaryIRSProfile.domain.injective ((jK).injective (h.trans ix))
    have KG:=(Finset.mem_filter.mp mi).2
    rw[ij] at KG;omega
   let y:=D.y j
   let yy:=ext (KT (C y))
   have vY:shiftedV y=v+yy:=by simp only[shiftedV,v,yy,map_add]
   have pY:shiftedP y=lN+AL8*yy:=by simp only[shiftedP,lN,AL8,yy,map_add,map_mul]
   have rY:shiftedR y=APc+AL8*yy ^ 2:=by simp only[shiftedR,APc,AL8,yy,map_add,map_mul,map_pow]
   obtain ⟨_,Af5,BgM⟩:=uuy AL8 lN APc v yy
   have dY:M ^ 2*k=(shiftedP y) ^ 2+AL8*shiftedR y:=by rw[pY,rY,Af5];exact det
   have uY:M ^ 2*u=shiftedR y+AL8*(shiftedV y) ^ 2:=by rw[vY,rY,BgM];exact quo
   have AFp:AF5=(if D.k j=3 then 1 else 0):=cr
   have c0:0≤AF5:=by rw[AFp];split<;>omega
   have co:=G1U s j hi (Kw j) (ADn j) bn p q r qn p2 q2 r2 x ix
   have co':(shiftedP y=0∨1+2*AF5≤ord x (shiftedP y))∧2*AF5≤ord x AL8∧
     (shiftedR y=0∨2+2*AF5≤ord x (shiftedR y))∧
     (shiftedV y≠0→ ord x (shiftedV y)≤0→
      (shiftedP y=0∨3+4*AF5≤2*ord x (shiftedP y)+ord x (shiftedV y))∧
      1+4*AF5≤2*ord x AL8+ord x (shiftedV y)∧
       (shiftedR y=0∨5+4*AF5≤2*ord x (shiftedR y)+ord x (shiftedV y))):=by
    rw[AFp];exact co
   obtain ⟨pC,qC,rC,mix⟩:=co'
   obtain ⟨m,m0,mC,kC,uC,_,_,deep⟩:=G1Y (p:=shiftedP y) (q:=AL8)
    (r:=shiftedR y) (V:=shiftedV y) (M:=M) (k:=k) (U:=u)
    x qN mN kN uN dY uY me AF5 c0 pC qC rC mix
   have b1:1≤ord x b:=by
    dsimp only[b]
    rw[ix,ucj,← eq_rootMultiplicity_map (jK).injective]
    have d:=(rootMultiplicity_pos bn).mpr (upT j hi)
    omega
   obtain ⟨ad,bd⟩:=u4x s j (Kw j)
   have ad':Ou (a*shiftedV y)=0∨2*AF5≤ord x (Ou (a*shiftedV y)):=by
    dsimp only[a,shiftedV]
    rw[← map_mul,uh8,ix]
    have d:(2:ℤ)*AF5≤↑(2*D.k j-4:ℕ):=by rw[AFp];split<;>omega
    exact uqD _ _ _ (ad.imp_right (d.trans ·))
   have bd':Ou (b*shiftedV y)=0∨2+2*AF5≤ord x (Ou (b*shiftedV y)):=by
    dsimp only[b,shiftedV]
    rw[← map_mul,uh8,ix]
    have d:(2:ℤ)+2*AF5≤↑(2*D.k j-2:ℕ):=by rw[AFp];split<;>omega
    exact uqD _ _ _ (bd.imp_right (d.trans ·))
   have b3:1+2*AF5≤ord x b:=by
    dsimp only[b]
    rw[ix,ucj,← eq_rootMultiplicity_map (jK).injective]
    have h:2*D.k j-3≤(D.gj 1).rootMultiplicity (BinaryIRSProfile.domain j):=
     (le_rootMultiplicity_iff bn).mpr (ujA.ul2 j)
    rw[AFp];split<;>omega
   refine ⟨LI (a:=a) (Q:=AL8) (k:=k) (u:=u) (V:=shiftedV y) x 1 m A3g AF5
    bN me (Or.inl low) cs a0 (by rw[low];linarith only[b1]) DFb m0 mC
    (by simpa only [low,mul_zero,sub_zero] using kC)
    (by simpa only [low,mul_zero,add_zero] using uC)
    (by simpa only [low,sub_zero] using deep) (by rw[low];exact bd'.imp_right (by omega)),?_⟩
   exact K9 x 1 m A3g AF5 aN bN qN (Or.inl low) cs (Or.inr ⟨rfl,low⟩) me
    (by rw[low];simpa using b3) DFb m0 mC
    (by simpa only[low,mul_zero,sub_zero] using kC)
    (by simpa only[low,mul_zero,add_zero] using uC)
    (by simpa only[low,sub_zero] using deep) (did y)
    ad' (by rw[low];simpa using bd')
  ·have low:A3g=1:=by
    unfold A3g oM
    apply if_pos
    exact Finset.mem_map.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩,ix.symm⟩
   have AFp:AF5=0:=by rw[show AF5=udQ D x from rfl,cr,if_neg (by omega)]
   exact off 1 me low (Or.inr rfl) AFp
 ·have me:ord x M=0:=usX x loc
  have low:A3g=0:=by
   unfold A3g oM
   apply if_neg
   intro h
   obtain ⟨i,_,e⟩:=Finset.mem_map.mp h
   exact loc ⟨i,e.symm⟩
  exact off 0 me low (Or.inl rfl) (u6F D x loc)

theorem M5q {D:Mt} {s:Ra D} {p q r:K[X]}
  (d:EpO s p q r) (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0)
  (p2:p ^ 2=(D.gj 2*D.gj 0).derivative)
  (q2:q ^ 2=(D.gj 2*D.gj 1).derivative) (r2:r ^ 2=(D.gj 1*D.gj 0).derivative)
  (Kw:∀ i,D.k i≤3)
  (ADn:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0∨
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) (x:L):
  let k:=ext (udG p q r)
  let u:=ext (ud5 s q r)
  let Q:=ext (KT q)
  let a:=ext (KT (D.gj 2))
  let i:=oM D x
  let c:=udQ D x
  6*c≤ord x k+ord x u+ord x Q+4*i∧
   5*c+ord x a%2≤ord x k+ord x u+ord x Q+5*i∧
   6*c≤ord x u+3*ord x Q+2*i∧
   5*c+ord x a%2≤ord x u+3*ord x Q+3*i:=by
 exact (LH3 d p0 bn qn p2 q2 r2 Kw ADn x).1
