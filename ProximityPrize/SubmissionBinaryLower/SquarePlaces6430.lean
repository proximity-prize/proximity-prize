import ProximityPrize.SubmissionBinaryLower.FlatNative70
import ProximityPrize.SubmissionBinaryLower.CollectNative68
import ProximityPrize.SubmissionBinaryLower.FourthAb47
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Hv
open Polynomial ubl lY Fl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 770000
attribute [local irreducible] jF
set_option maxRecDepth 4900
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
private theorem nz (p:K[X]) (pn:p≠0):ji p≠0:=
 fun z=> pn ((IsFractionRing.injective K[X] E) (by simpa [ji] using z))
private noncomputable def support (u:G):Finset L:=
 (ratModel u).num.roots.toFinset∪(ratModel u).denom.roots.toFinset
private theorem ujZ (u:E) (un:u≠0) (s:Finset L) (h:support (ext u)⊆s):
  (∑ x∈s,ord x (ext u))=jO u:=by
 rw[ujp _ _ (Finset.subset_union_left.trans h) (Finset.subset_union_right.trans h)]
 exact uec jK u un
private theorem Mn:ji jF≠0:=nz _ (fun z => by
 have h:=UZ
 rw[z,natDegree_zero] at h
 omega)
private theorem hKm {F:Type*} [Field F] [CharP F 2] (p:F[X]) (pn:p≠0):
  ((sY.denominator p).natDegree:ℤ)≤(p.natDegree:ℤ):=by
 have dv:sY.denominator p ∣ p:=by
  let g:=EuclideanDomain.gcd p p.derivative
  have gd:g∣p:=EuclideanDomain.gcd_dvd_left _ _
  have gn:=ne_zero_of_dvd_ne_zero pn gd
  exact ⟨g,by rw[mul_comm];exact (EuclideanDomain.mul_div_cancel' gn gd).symm⟩
 exact Int.ofNat_le.mpr (Polynomial.natDegree_le_of_dvd dv pn)
private theorem lPE (D:kA)
  (aCap:((D.gj 2).natDegree:ℤ)≤(D.W_F:ℤ)-5242874)
  (gateI:1000*((D.W_F:ℤ)-5242874)+1360*((D.n0+D.n1:ℕ):ℤ)<337685001+1053*(D.n3:ℤ))
  (short39:1000*((D.W_F:ℤ)-5242874)+1300*(2*(D.n0:ℤ)+(D.n1:ℤ))≤320796000+1197*(D.n3:ℤ))
  (pr:296004287051≤1000000*((D.W_F:ℤ)-5242874)+2438450*(D.n0:ℤ)+1219161*(D.n1:ℤ)
    -1153087*(D.n3:ℤ)-81240*((sY.denominator (D.gj 2)).natDegree:ℤ)):
  ujH D:=by
 let t:ℤ:=(D.W_F:ℤ)-5242874
 let l:ℤ:=(D.n0+D.n1:ℕ)
 let z:ℤ:=(sY.denominator (D.gj 2)).natDegree
 have za:z≤((D.gj 2).natDegree:ℤ):=hKm _ D.GV
 change ((D.gj 2).natDegree:ℤ)≤t at aCap
 unfold ujH
 by_cases heavy73:299784*1000000≤1000000*t+2478426*(D.n0:ℤ)+1239127*(D.n1:ℤ)-
   1147673*(D.n3:ℤ)-72576*z+22780*(Ef.HV D:ℤ)
 ·iterate 9 right
  exact Or.inl (Or.inl heavy73)
 push Not at heavy73
 by_cases pr7:298224*1000000≤1000000*t+2460846*(D.n0:ℤ)+1230349*(D.n1:ℤ)-1146553*(D.n3:ℤ)-75293*z+144*(Ef.HV D:ℤ)
 ·iterate 7 right
  exact .inl pr7
 push Not at pr7
 by_cases pr10:297478*1000000≤1000000*t+2434298*(D.n0:ℤ)+1217079*(D.n1:ℤ)-1122903*(D.n3:ℤ)-74742*z+31034*(Ef.HV D:ℤ)
 ·iterate 9 right
  left
  iterate 1 right
  exact .inl pr10
 push Not at pr10
 by_cases pr16:297683*1000000≤1000000*t+2446384*(D.n0:ℤ)+1223102*(D.n1:ℤ)-1143624*(D.n3:ℤ)-74742*z+147*(Ef.HV D:ℤ)
 ·iterate 9 right
  left
  iterate 7 right
  exact .inl pr16
 push Not at pr16
 iterate 16 right
 left
 refine ⟨?_,pr⟩
 intro actual73
 change 1000*t+1360*l<337685001+1053*(D.n3:ℤ) at gateI
 have lval:l=(D.n0:ℤ)+D.n1:=by simp[l]
 have n0:0≤(D.n0:ℤ):=by positivity
 have n1:0≤(D.n1:ℤ):=by positivity
 have n3:0≤(D.n3:ℤ):=by positivity
 change 0≤1787079676-t-3288*z-2770*(D.n0:ℤ)-2770*(D.n1:ℤ)-66*(D.n3:ℤ)-2770*(Ef.HV D:ℤ)
 linarith only[pr7,pr10,pr16,pr,n0,n3]
set_option maxHeartbeats 29000000 in
private theorem closeAr81 (t a k e φ ε z v l n0 n1 ρ T u b ex:ℤ)
  (abl:4*ρ=2097152+4*T) (Di:(1048576+φ)-e= -u)
  (bc:b≤2*t-2) (ep:0≤ex)
  (y:1000000*t+2316888*n0+1158323*n1-1124016*v-98910*z+129*ex<288503*1000000)
  (x5:1000000*t+2284487*n0+1142110*n1-1125920*v-108072*z+117*ex<286390*1000000)
  (x16:1000000*t+2446384*n0+1223102*n1-1143624*v-74742*z+147*ex<297683*1000000)
  (x19:1000000*t+2336795*n0+1168273*n1-1114047*v-90374*z+119*ex<290797*1000000)
  (p:l=n0+n1) (n0p:0≤ n0) (n1p:0≤ n1) (vp:0≤ v) (zp:0≤ z)
  (za:z≤a) (aCap:a≤ t) (ecap:0≤ε) (kcap:k+ε+5≤2*t)
  (phiCap:2*φ+ε+3≤2*t) (Rlo:524288+4*v≤ρ+k+3*l)
  (comb:2097152+2*φ+8*v+z≤2*e+2*k+8*l+a)
  (h:2*a+4*ρ≤e) (h1:e≤2*φ+2*ε-2)
  (x8:1000000*t+2276421*n0+1138094*n1-1113172*v-105408*z+125*ex<286466*1000000)
  (x11:1000000*t+2137647*n0+1068663*n1-1070781*v-129025*z+104*ex<280613*1000000)
  (more:2097152+2*φ+8*v+n1≤2*e+2*k+8*l+a)
  (neg:1000000*t+2438450*n0+1219161*n1-1153087*v-81240*z<296004287051)
  (fg:2*φ+4*(k+u)≤2*a+6*(k+T))
  (q2:0≤8*(6*(k+T)+(k+u)-3*ρ-2*n1+25*l-17*v)+4*(4*(k+T)+t+φ-4*ρ)+3*(t+4*ε-a-2097156-4*T))
  (nb:¬ut2.btj t n0 n1 v ex z) (nc:¬ut2.bAa t n0 n1 v ex z)
  (nm:¬ut2.bPW t n0 n1 v ex z)
  (nq:¬ut2.cv8 t n0 n1 v ex z)
  (akD:uxW.K5I a φ (k+T) (k+u) ρ T u l n1 b z v (t+4*ε-a-2097156-4*T))
  (x18:1000000*t+2418879*n0+1209322*n1-1118652*v-76475*z+30003*ex<296536*1000000)
  (OZ:0≤4*(-a-φ+5*(k+T)-3*ρ+24*l-4*n1-11*v+z)+(t+4*ε-a-2097156-4*T)+8*(a+2*(k+T)-ρ))
  (row:uxW.Data.eog a φ k (k+T) (k+u) ρ l n1 v z T t ε) : False:=by
 unfold ut2.btj at nb
 unfold ut2.bAa at nc
 unfold ut2.bPW at nm
 unfold uxW.Data.eog at row
 rcases row with row|row|row|row|row|row
 ·unfold uxW.K5I at akD
  dsimp only at akD
  rcases akD with (m|m)|(m|m|m|m)|m|(m|m)|m
  ·linarith only[abl,ep,x16,p,n0p,vp,zp,za,aCap,kcap,phiCap,Rlo,h,h1,m]
  ·linarith only[abl,ep,y,p,n0p,n1p,zp,za,aCap,ecap,kcap,phiCap,h,h1,m]
  ·linarith only[abl,ep,x19,p,n0p,vp,aCap,kcap,phiCap,Rlo,comb,h,h1,nb,row]
  ·linarith only[abl,ep,x19,p,n0p,vp,aCap,kcap,phiCap,Rlo,comb,h,h1,nb,row]
  ·linarith only[abl,ep,y,x16,x19,p,n0p,n1p,aCap,kcap,phiCap,comb,h,h1,m]
  ·linarith only[abl,ep,x19,p,n0p,vp,aCap,kcap,phiCap,Rlo,comb,h,h1,nb,row]
  ·linarith only[abl,ep,x19,p,n0p,vp,aCap,kcap,phiCap,Rlo,comb,h,h1,nb,row]
  ·linarith only[abl,ep,y,x16,p,n0p,vp,aCap,kcap,phiCap,Rlo,h,h1,more,m]
  ·linarith only[abl,ep,x16,p,n0p,zp,za,aCap,kcap,phiCap,Rlo,comb,h,h1,m]
  ·linarith only[abl,Di,ep,p,n0p,aCap,kcap,phiCap,Rlo,comb,h,h1,x11,more,q2,m]
 ·unfold uxW.K5I at akD
  dsimp only at akD
  rcases akD with (m|m)|(m|m|m|m)|m|(m|m)|m
  ·linarith only[abl,ep,x16,p,n0p,vp,zp,za,aCap,kcap,phiCap,Rlo,h,h1,m]
  ·linarith only[abl,ep,y,p,n0p,n1p,zp,za,aCap,ecap,kcap,phiCap,h,h1,m]
  ·linarith only[abl,Di,bc,ep,y,x16,p,n0p,aCap,kcap,phiCap,Rlo,comb,h,h1,m,row]
  ·linarith only[abl,Di,ep,y,x16,p,n0p,aCap,kcap,phiCap,Rlo,comb,h,h1,m,row]
  ·linarith only[abl,ep,y,x16,x19,p,n0p,n1p,aCap,kcap,phiCap,comb,h,h1,m]
  ·linarith only[abl,Di,ep,y,x16,p,n0p,aCap,kcap,phiCap,Rlo,comb,h,h1,m,row]
  ·linarith only[abl,Di,ep,y,x16,p,n0p,aCap,kcap,phiCap,Rlo,comb,h,h1,m,row]
  ·linarith only[abl,ep,y,x16,p,n0p,vp,aCap,kcap,phiCap,Rlo,h,h1,more,m]
  ·linarith only[abl,ep,x16,p,n0p,zp,za,aCap,kcap,phiCap,Rlo,comb,h,h1,m]
  ·linarith only[abl,Di,ep,p,n0p,aCap,kcap,phiCap,Rlo,comb,h,h1,x11,more,q2,m]
 ·unfold uxW.K5I at akD
  dsimp only at akD
  rcases akD with (m|m)|(m|m|m|m)|m|(m|m)|m
  ·linarith only[abl,ep,x16,p,n0p,vp,zp,za,aCap,kcap,phiCap,Rlo,h,h1,m]
  ·linarith only[abl,ep,y,p,n0p,n1p,zp,za,aCap,ecap,kcap,phiCap,h,h1,m]
  ·linarith only[abl,Di,bc,ep,x5,p,n0p,aCap,kcap,phiCap,Rlo,comb,h,h1,nb,m,row]
  ·linarith only[abl,Di,ep,y,x16,p,n0p,aCap,kcap,phiCap,Rlo,comb,h,h1,m,row]
  ·linarith only[abl,ep,y,x16,x19,p,n0p,n1p,aCap,kcap,phiCap,comb,h,h1,m]
  ·linarith only[abl,Di,ep,y,x16,p,n0p,aCap,kcap,phiCap,Rlo,comb,h,h1,m,row]
  ·linarith only[abl,Di,ep,y,x5,p,n0p,aCap,kcap,phiCap,Rlo,comb,h,h1,m,row]
  ·linarith only[abl,ep,y,x16,p,n0p,vp,aCap,kcap,phiCap,Rlo,h,h1,more,m]
  ·linarith only[abl,ep,x16,p,n0p,zp,za,aCap,kcap,phiCap,Rlo,comb,h,h1,m]
  ·linarith only[abl,Di,ep,p,n0p,aCap,kcap,phiCap,Rlo,comb,h,h1,x11,more,q2,m]
 ·unfold uxW.K5I at akD
  dsimp only at akD
  rcases akD with (m|m)|(m|m|m|m)|m|(m|m)|m
  ·linarith only[abl,ep,x16,p,n0p,vp,zp,za,aCap,kcap,phiCap,Rlo,h,h1,m]
  ·linarith only[abl,ep,y,p,n0p,n1p,zp,za,aCap,ecap,kcap,phiCap,h,h1,m]
  ·linarith only[Di,ep,y,x19,p,n0p,aCap,kcap,phiCap,Rlo,comb,h,h1,x18,row]
  ·linarith only[Di,ep,y,x19,p,n0p,aCap,kcap,phiCap,Rlo,comb,h,h1,x18,row]
  ·linarith only[abl,ep,y,x16,x19,p,n0p,n1p,aCap,kcap,phiCap,comb,h,h1,m]
  ·linarith only[Di,ep,y,x19,p,n0p,aCap,kcap,phiCap,Rlo,comb,h,h1,x18,row]
  ·linarith only[Di,ep,y,x19,p,n0p,aCap,kcap,phiCap,Rlo,comb,h,h1,x18,row]
  ·linarith only[abl,ep,y,x16,p,n0p,vp,aCap,kcap,phiCap,Rlo,h,h1,more,m]
  ·linarith only[abl,ep,x16,p,n0p,zp,za,aCap,kcap,phiCap,Rlo,comb,h,h1,m]
  ·linarith only[abl,Di,ep,p,n0p,aCap,kcap,phiCap,Rlo,comb,h,h1,x11,more,q2,m]
 ·unfold uxW.K5I at akD
  dsimp only at akD
  rcases akD with (m|m)|(m|m|m|m)|m|(m|m)|m
  ·linarith only[abl,ep,x16,p,n0p,vp,zp,za,aCap,kcap,phiCap,Rlo,h,h1,m]
  ·linarith only[abl,ep,y,p,n0p,n1p,zp,za,aCap,ecap,kcap,phiCap,h,h1,m]
  ·linarith only[Di,ep,x16,x19,p,n0p,vp,aCap,kcap,phiCap,Rlo,comb,h,h1,row]
  ·linarith only[Di,ep,x16,x19,p,n0p,vp,aCap,kcap,phiCap,Rlo,comb,h,h1,row]
  ·linarith only[abl,ep,y,x16,x19,p,n0p,n1p,aCap,kcap,phiCap,comb,h,h1,m]
  ·linarith only[Di,ep,x16,x19,p,n0p,vp,aCap,kcap,phiCap,Rlo,comb,h,h1,row]
  ·linarith only[Di,ep,x16,x19,p,n0p,vp,aCap,kcap,phiCap,Rlo,comb,h,h1,row]
  ·linarith only[abl,ep,y,x16,p,n0p,vp,aCap,kcap,phiCap,Rlo,h,h1,more,m]
  ·linarith only[abl,ep,x16,p,n0p,zp,za,aCap,kcap,phiCap,Rlo,comb,h,h1,m]
  ·linarith only[abl,Di,ep,p,n0p,aCap,kcap,phiCap,Rlo,comb,h,h1,x11,more,q2,m]
 ·unfold uxW.K5I at akD
  dsimp only at akD
  rcases akD with (m|m)|(m|m|m|m)|m|(m|m)|m
  ·linarith only[abl,ep,x16,p,n0p,vp,zp,za,aCap,kcap,phiCap,Rlo,h,h1,m]
  ·linarith only[abl,ep,y,p,n0p,n1p,zp,za,aCap,ecap,kcap,phiCap,h,h1,m]
  ·linarith only[abl,Di,ep,y,x19,p,n0p,vp,aCap,kcap,phiCap,Rlo,comb,h,h1,row]
  ·linarith only[abl,Di,ep,y,x19,p,n0p,vp,aCap,kcap,phiCap,Rlo,comb,h,h1,row]
  ·linarith only[abl,ep,y,x16,x19,p,n0p,n1p,aCap,kcap,phiCap,comb,h,h1,m]
  ·linarith only[abl,Di,ep,y,x19,p,n0p,vp,aCap,kcap,phiCap,Rlo,comb,h,h1,row]
  ·linarith only[abl,Di,ep,y,x19,p,n0p,vp,aCap,kcap,phiCap,Rlo,comb,h,h1,row]
  ·linarith only[abl,ep,y,x16,p,n0p,vp,aCap,kcap,phiCap,Rlo,h,h1,more,m]
  ·linarith only[abl,ep,x16,p,n0p,zp,za,aCap,kcap,phiCap,Rlo,comb,h,h1,m]
  ·linarith only[abl,Di,ep,p,n0p,aCap,kcap,phiCap,Rlo,comb,h,h1,x11,more,q2,m]
set_option maxHeartbeats 29000000 in
private theorem ihP (t a k e φ ε z v l n0 n1 ρ T u b ex:ℤ)
  (abl:4*ρ=2097152+4*T) (Di:(1048576+φ)-e= -u)
  (bc:b≤2*t-2) (ep:0≤ex)
  (y:1000000*t+2316888*n0+1158323*n1-1124016*v-98910*z+129*ex<288503*1000000)
  (x5:1000000*t+2284487*n0+1142110*n1-1125920*v-108072*z+117*ex<286390*1000000)
  (x16:1000000*t+2446384*n0+1223102*n1-1143624*v-74742*z+147*ex<297683*1000000)
  (x19:1000000*t+2336795*n0+1168273*n1-1114047*v-90374*z+119*ex<290797*1000000)
  (p:l=n0+n1) (n0p:0≤ n0) (n1p:0≤ n1) (vp:0≤ v) (zp:0≤ z)
  (za:z≤a) (aCap:a≤ t) (ecap:0≤ε) (kcap:k+ε+5≤2*t)
  (phiCap:2*φ+ε+3≤2*t) (Rlo:524288+4*v≤ρ+k+3*l)
  (comb:2097152+2*φ+8*v+z≤2*e+2*k+8*l+a)
  (h:2*a+4*ρ≤e) (h1:e≤2*φ+2*ε-2)
  (x8:1000000*t+2276421*n0+1138094*n1-1113172*v-105408*z+125*ex<286466*1000000)
  (x11:1000000*t+2137647*n0+1068663*n1-1070781*v-129025*z+104*ex<280613*1000000)
  (more:2097152+2*φ+8*v+n1≤2*e+2*k+8*l+a)
  (neg:1000000*t+2438450*n0+1219161*n1-1153087*v-81240*z<296004287051)
  (fg:2*φ+4*(k+u)≤2*a+6*(k+T))
  (q2:0≤8*(6*(k+T)+(k+u)-3*ρ-2*n1+25*l-17*v)+4*(4*(k+T)+t+φ-4*ρ)+3*(t+4*ε-a-2097156-4*T))
  (nb:¬ut2.btj t n0 n1 v ex z) (nc:¬ut2.bAa t n0 n1 v ex z)
  (nm:¬ut2.bPW t n0 n1 v ex z)
  (nq:¬ut2.cv8 t n0 n1 v ex z)
  (akD:uxW.K5I a φ (k+T) (k+u) ρ T u l n1 b z v (t+4*ε-a-2097156-4*T))
  (x18:1000000*t+2418879*n0+1209322*n1-1118652*v-76475*z+30003*ex<296536*1000000)
  (ntar:¬ut2.uHB81 t n0 n1 v ex z)
  (hb:uxW.Data.dyh a φ k (k+T) (k+u) ρ l n1 v z T t ε) : False:=by
 unfold uxW.Data.dyh at hb
 rcases hb with OZ|OZ|⟨OZ,cl⟩
 ·exfalso;linarith only[abl,Di,ep,y,x5,x16,p,n0p,vp,aCap,kcap,phiCap,comb,h,h1,OZ]
 ·exfalso;linarith only[abl,Di,ep,y,p,n0p,n1p,vp,za,aCap,kcap,phiCap,comb,h,h1,OZ]
 unfold uxW.Data.enc at cl
 have pay:=closeAr81 t a k e φ ε z v l n0 n1 ρ T u b ex abl Di bc ep y x5 x16 x19 p n0p n1p vp zp za aCap ecap kcap phiCap Rlo comb h h1 x8 x11 more neg fg q2 nb nc nm nq akD x18 OZ
 unfold ut2.btj at nb
 unfold ut2.bAa at nc
 unfold ut2.bPW at nm
 have zz:z≤434716:=by linarith only[ep,x19,p,n0p,vp,za,aCap,kcap,phiCap,Rlo,comb,h,h1]
 have tar:100000000*t+231883137*n0+115934414*n1-110976849*v-9443331*z≤28938162700000:=le_of_not_gt (fun h=>ntar ⟨zz,h⟩)
 unfold uxW.K5I at akD
 dsimp only at akD
 rcases akD with (m|m)|(m|m|m|m)|m|(m|m)|m
 ·linarith only[abl,ep,x16,p,n0p,vp,zp,za,aCap,kcap,phiCap,Rlo,h,h1,m]
 ·linarith only[abl,ep,y,p,n0p,n1p,zp,za,aCap,ecap,kcap,phiCap,h,h1,m]
 ·specialize cl (by linarith only[abl])
   (by linarith only[abl,Di,ep,x19,p,n0p,vp,za,aCap,kcap,phiCap,Rlo,h,h1,OZ])
   (by linarith only[abl,Di,ep,p,n0p,aCap,kcap,phiCap,comb,h,h1,x11,more,nc,OZ])
   (by linarith only[abl,Di,ep,p,n0p,aCap,kcap,phiCap,comb,h,h1,x11,more,nc,OZ])
   (by linarith only[abl,Di,ep,p,n0p,aCap,kcap,phiCap,comb,h,h1,x11,more,nc,OZ])
   (by linarith only[abl,Di,ep,x19,p,n0p,vp,za,aCap,kcap,phiCap,Rlo,h,h1,OZ])
   (by linarith only[abl,ep,p,n0p,aCap,kcap,phiCap,comb,h,h1,x11,more,nc,OZ])
   (by linarith only[abl,Di,bc,p,n0p,aCap,kcap,phiCap,Rlo,comb,h,h1,nc,OZ,m])
   (by linarith only[abl,Di,ep,x19,p,n0p,vp,za,aCap,kcap,phiCap,Rlo,h,h1,OZ])
  have row:=cl.resolve_left pay
  unfold uxW.Data.DualPay81 at row
  rcases row with row|row|row|row|row|row|row|row|row|row|row|row|row|row|row|row|row|row|row|⟨hh,row⟩|row
  ·linarith only[abl,Di,bc,p,n0p,aCap,kcap,phiCap,Rlo,comb,h,h1,nc,OZ,m,row]
  ·linarith only[abl,Di,p,n0p,vp,za,aCap,kcap,phiCap,Rlo,comb,h,h1,tar,row]
  ·linarith only[abl,Di,p,n0p,vp,za,aCap,kcap,phiCap,Rlo,comb,h,h1,tar,row]
  ·linarith only[abl,Di,p,n0p,vp,aCap,kcap,phiCap,Rlo,comb,h,h1,nm,tar,row]
  ·linarith only[abl,Di,bc,p,n0p,aCap,kcap,phiCap,comb,h,h1,nc,nm,OZ,m,row]
  ·linarith only[abl,Di,p,n0p,vp,aCap,kcap,phiCap,Rlo,comb,h,h1,nm,tar,row]
  ·linarith only[abl,Di,bc,p,n0p,aCap,kcap,phiCap,comb,h,h1,nc,nm,OZ,m,row]
  ·linarith only[abl,Di,bc,ep,p,n0p,aCap,kcap,phiCap,Rlo,comb,h,h1,nb,m,x18,row]
  ·linarith only[abl,Di,bc,p,n0p,aCap,kcap,phiCap,Rlo,comb,h,h1,nb,nm,m,row]
  ·linarith only[abl,Di,ep,x19,p,n0p,za,aCap,kcap,phiCap,Rlo,comb,h,h1,tar,row]
  ·linarith only[abl,Di,bc,ep,p,n0p,aCap,kcap,phiCap,Rlo,comb,h,h1,nb,m,x18,row]
  ·linarith only[abl,Di,bc,p,n0p,aCap,kcap,phiCap,Rlo,comb,h,h1,nb,nm,m,row]
  ·linarith only[abl,Di,bc,ep,p,n0p,aCap,kcap,phiCap,Rlo,comb,h,h1,nb,m,x18,row]
  ·linarith only[abl,p,n0p,vp,aCap,kcap,phiCap,Rlo,comb,h,h1,nc,OZ,row]
  ·linarith only[abl,Di,bc,ep,p,n0p,aCap,kcap,phiCap,Rlo,comb,h,h1,nb,m,x18,row]
  ·linarith only[abl,Di,bc,ep,p,n0p,aCap,kcap,phiCap,Rlo,comb,h,h1,nb,m,x18,row]
  ·linarith only[abl,Di,bc,p,n0p,aCap,kcap,phiCap,Rlo,comb,h,h1,nb,nm,m,row]
  ·linarith only[abl,Di,p,n0p,vp,za,aCap,kcap,phiCap,Rlo,comb,h,h1,tar,row]
  ·linarith only[abl,Di,bc,p,n0p,aCap,kcap,phiCap,Rlo,comb,h,h1,nc,OZ,m,row]
  ·linarith only[abl,Di,p,n0p,aCap,kcap,phiCap,Rlo,comb,h1,nb,nm,OZ,hh,row]
  ·linarith only[abl,Di,ep,x19,p,n0p,vp,za,aCap,kcap,phiCap,Rlo,h,h1,OZ,row]
 ·specialize cl (by linarith only[abl])
   (by linarith only[abl,Di,ep,x19,p,n0p,vp,za,aCap,kcap,phiCap,Rlo,h,h1,OZ])
   (by linarith only[abl,Di,ep,p,n0p,aCap,kcap,phiCap,comb,h,h1,x11,more,nc,OZ])
   (by linarith only[abl,Di,ep,p,n0p,aCap,kcap,phiCap,comb,h,h1,x11,more,nc,OZ])
   (by linarith only[abl,Di,ep,p,n0p,aCap,kcap,phiCap,comb,h,h1,x11,more,nc,OZ])
   (by linarith only[abl,Di,ep,x19,p,n0p,vp,za,aCap,kcap,phiCap,Rlo,h,h1,OZ])
   (by linarith only[abl,ep,p,n0p,aCap,kcap,phiCap,comb,h,h1,x11,more,nc,OZ])
   (by linarith only[abl,Di,p,n0p,vp,aCap,kcap,phiCap,Rlo,comb,h,h1,nc,m])
   (by linarith only[abl,Di,ep,x19,p,n0p,vp,za,aCap,kcap,phiCap,Rlo,h,h1,OZ])
  have row:=cl.resolve_left pay
  unfold uxW.Data.DualPay81 at row
  rcases row with row|row|row|row|row|row|row|row|row|row|row|row|row|row|row|row|row|row|row|⟨hh,row⟩|row
  ·linarith only[abl,Di,p,n0p,vp,aCap,kcap,phiCap,Rlo,comb,h,h1,nc,m,row]
  ·linarith only[abl,Di,p,n0p,vp,za,aCap,kcap,phiCap,Rlo,comb,h,h1,tar,row]
  ·linarith only[abl,Di,p,n0p,vp,za,aCap,kcap,phiCap,Rlo,comb,h,h1,tar,row]
  ·linarith only[abl,Di,p,n0p,vp,aCap,kcap,phiCap,Rlo,comb,h,h1,nm,tar,row]
  ·linarith only[abl,Di,p,n0p,vp,aCap,kcap,phiCap,comb,h,h1,nc,nm,m,row]
  ·linarith only[abl,Di,p,n0p,vp,aCap,kcap,phiCap,Rlo,comb,h,h1,nm,tar,row]
  ·linarith only[abl,Di,p,n0p,vp,aCap,kcap,phiCap,comb,h,h1,nc,nm,m,row]
  ·linarith only[abl,Di,ep,x19,p,n0p,aCap,kcap,phiCap,Rlo,comb,h,h1,m,x18,row]
  ·linarith only[abl,Di,p,n0p,aCap,kcap,phiCap,Rlo,comb,h,h1,nb,nm,m,row]
  ·linarith only[abl,Di,ep,x19,p,n0p,za,aCap,kcap,phiCap,Rlo,comb,h,h1,tar,row]
  ·linarith only[abl,Di,ep,x19,p,n0p,aCap,kcap,phiCap,Rlo,comb,h,h1,m,tar,row]
  ·linarith only[abl,Di,p,n0p,aCap,kcap,phiCap,Rlo,comb,h,h1,nb,nm,m,row]
  ·linarith only[abl,Di,p,n0p,aCap,kcap,phiCap,Rlo,comb,h,h1,nb,m,tar,row]
  ·linarith only[abl,Di,p,n0p,vp,aCap,kcap,phiCap,Rlo,comb,h,h1,nc,m,row]
  ·linarith only[abl,Di,ep,x19,p,n0p,aCap,kcap,phiCap,Rlo,comb,h,h1,m,x18,row]
  ·linarith only[abl,Di,ep,x19,p,n0p,aCap,kcap,phiCap,Rlo,comb,h,h1,m,x18,row]
  ·linarith only[abl,Di,p,n0p,aCap,kcap,phiCap,Rlo,comb,h,h1,nb,nm,m,row]
  ·linarith only[abl,Di,p,n0p,vp,za,aCap,kcap,phiCap,Rlo,comb,h,h1,tar,row]
  ·linarith only[abl,Di,p,n0p,vp,aCap,kcap,phiCap,Rlo,comb,h,h1,nc,m,row]
  ·linarith only[abl,Di,ep,y,p,n0p,vp,aCap,kcap,phiCap,Rlo,comb,h1,nc,m,hh]
  ·linarith only[abl,Di,ep,x19,p,n0p,vp,za,aCap,kcap,phiCap,Rlo,h,h1,OZ,row]
 ·linarith only[abl,ep,y,x16,x19,p,n0p,n1p,aCap,kcap,phiCap,comb,h,h1,m]
 ·specialize cl (by linarith only[abl])
   (by linarith only[abl,Di,ep,x19,p,n0p,vp,za,aCap,kcap,phiCap,Rlo,h,h1,OZ])
   (by linarith only[abl,Di,ep,p,n0p,aCap,kcap,phiCap,comb,h,h1,x11,more,nc,OZ])
   (by linarith only[abl,Di,ep,p,n0p,aCap,kcap,phiCap,comb,h,h1,x11,more,nc,OZ])
   (by linarith only[abl,Di,ep,p,n0p,aCap,kcap,phiCap,comb,h,h1,x11,more,nc,OZ])
   (by linarith only[abl,Di,ep,x19,p,n0p,vp,za,aCap,kcap,phiCap,Rlo,h,h1,OZ])
   (by linarith only[abl,ep,p,n0p,aCap,kcap,phiCap,comb,h,h1,x11,more,nc,OZ])
   (by linarith only[abl,Di,p,n0p,vp,aCap,kcap,phiCap,Rlo,comb,h1,nm,OZ,m])
   (by linarith only[abl,Di,ep,x19,p,n0p,vp,za,aCap,kcap,phiCap,Rlo,h,h1,OZ])
  have row:=cl.resolve_left pay
  unfold uxW.Data.DualPay81 at row
  rcases row with row|row|row|row|row|row|row|row|row|row|row|row|row|row|row|row|row|row|row|⟨hh,row⟩|row
  ·linarith only[abl,Di,p,n0p,vp,aCap,kcap,phiCap,Rlo,comb,h,h1,nc,m,row]
  ·linarith only[abl,Di,p,n0p,vp,za,aCap,kcap,phiCap,Rlo,comb,h,h1,tar,row]
  ·linarith only[abl,Di,p,n0p,vp,za,aCap,kcap,phiCap,Rlo,comb,h,h1,tar,row]
  ·linarith only[abl,Di,p,n0p,vp,aCap,kcap,phiCap,Rlo,comb,h,h1,nm,tar,row]
  ·linarith only[abl,Di,p,n0p,vp,aCap,kcap,phiCap,comb,h,h1,nc,nm,m,row]
  ·linarith only[abl,Di,p,n0p,vp,aCap,kcap,phiCap,Rlo,comb,h,h1,nm,tar,row]
  ·linarith only[abl,Di,p,n0p,vp,aCap,kcap,phiCap,comb,h,h1,nc,nm,m,row]
  ·linarith only[abl,Di,ep,x19,p,n0p,aCap,kcap,phiCap,Rlo,comb,h,h1,m,x18,row]
  ·linarith only[abl,Di,ep,x19,p,n0p,aCap,kcap,phiCap,Rlo,comb,h,h1,m,tar,row]
  ·linarith only[abl,Di,ep,x19,p,n0p,za,aCap,kcap,phiCap,Rlo,comb,h,h1,tar,row]
  ·linarith only[abl,Di,ep,x19,p,n0p,aCap,kcap,phiCap,Rlo,comb,h,h1,m,tar,row]
  ·linarith only[abl,Di,p,n0p,aCap,kcap,phiCap,Rlo,comb,h,h1,nb,nm,m,row]
  ·linarith only[abl,Di,ep,x19,p,n0p,aCap,kcap,phiCap,Rlo,comb,h,h1,m,x18,row]
  ·linarith only[abl,Di,p,n0p,vp,aCap,kcap,phiCap,Rlo,comb,h,h1,nc,m,row]
  ·linarith only[abl,Di,ep,x19,p,n0p,aCap,kcap,phiCap,Rlo,comb,h,h1,m,x18,row]
  ·linarith only[abl,Di,ep,x19,p,n0p,aCap,kcap,phiCap,Rlo,comb,h,h1,m,x18,row]
  ·linarith only[abl,Di,ep,x19,p,n0p,aCap,kcap,phiCap,Rlo,comb,h,h1,m,x18,row]
  ·linarith only[abl,Di,p,n0p,vp,za,aCap,kcap,phiCap,Rlo,comb,h,h1,tar,row]
  ·linarith only[abl,Di,p,n0p,vp,aCap,kcap,phiCap,Rlo,comb,h,h1,nc,m,row]
  ·linarith only[abl,Di,ep,y,p,n0p,vp,aCap,kcap,phiCap,Rlo,comb,h1,OZ,m,hh]
  ·linarith only[abl,Di,ep,x19,p,n0p,vp,za,aCap,kcap,phiCap,Rlo,h,h1,OZ,row]
 ·specialize cl (by linarith only[abl])
   (by linarith only[abl,Di,ep,x19,p,n0p,vp,za,aCap,kcap,phiCap,Rlo,h,h1,OZ])
   (by linarith only[abl,Di,ep,p,n0p,aCap,kcap,phiCap,comb,h,h1,x11,more,nc,OZ])
   (by linarith only[abl,Di,ep,p,n0p,aCap,kcap,phiCap,comb,h,h1,x11,more,nc,OZ])
   (by linarith only[abl,Di,ep,p,n0p,aCap,kcap,phiCap,comb,h,h1,x11,more,nc,OZ])
   (by linarith only[abl,Di,ep,x19,p,n0p,vp,za,aCap,kcap,phiCap,Rlo,h,h1,OZ])
   (by linarith only[abl,ep,p,n0p,aCap,kcap,phiCap,comb,h,h1,x11,more,nc,OZ])
   (by linarith only[abl,Di,p,n0p,aCap,kcap,phiCap,Rlo,comb,h,h1,nc,OZ,m])
   (by linarith only[abl,Di,ep,x19,p,n0p,vp,za,aCap,kcap,phiCap,Rlo,h,h1,OZ])
  have row:=cl.resolve_left pay
  unfold uxW.Data.DualPay81 at row
  rcases row with row|row|row|row|row|row|row|row|row|row|row|row|row|row|row|row|row|row|row|⟨hh,row⟩|row
  ·linarith only[abl,Di,p,n0p,aCap,kcap,phiCap,Rlo,comb,h,h1,nc,OZ,m,row]
  ·linarith only[abl,Di,p,n0p,vp,za,aCap,kcap,phiCap,Rlo,comb,h,h1,tar,row]
  ·linarith only[abl,Di,p,n0p,vp,za,aCap,kcap,phiCap,Rlo,comb,h,h1,tar,row]
  ·linarith only[abl,Di,p,n0p,vp,aCap,kcap,phiCap,Rlo,comb,h,h1,nm,tar,row]
  ·linarith only[abl,Di,p,n0p,vp,aCap,kcap,phiCap,comb,h,h1,nc,nm,m,row]
  ·linarith only[abl,Di,p,n0p,vp,aCap,kcap,phiCap,Rlo,comb,h,h1,nm,tar,row]
  ·linarith only[abl,Di,p,n0p,vp,aCap,kcap,phiCap,comb,h,h1,nc,nm,m,row]
  ·linarith only[abl,Di,ep,x19,p,n0p,aCap,kcap,phiCap,Rlo,comb,h,h1,m,x18,row]
  ·linarith only[abl,Di,p,n0p,aCap,kcap,phiCap,Rlo,comb,h,h1,nb,nm,m,row]
  ·linarith only[abl,Di,ep,x19,p,n0p,za,aCap,kcap,phiCap,Rlo,comb,h,h1,tar,row]
  ·linarith only[abl,Di,ep,x19,p,n0p,aCap,kcap,phiCap,Rlo,comb,h,h1,m,tar,row]
  ·linarith only[abl,Di,p,n0p,aCap,kcap,phiCap,Rlo,comb,h,h1,nb,nm,m,row]
  ·linarith only[abl,Di,p,n0p,aCap,kcap,phiCap,Rlo,comb,h,h1,nb,m,tar,row]
  ·linarith only[abl,p,n0p,vp,aCap,kcap,phiCap,Rlo,comb,h,h1,nc,OZ,row]
  ·linarith only[abl,Di,ep,x19,p,n0p,aCap,kcap,phiCap,Rlo,comb,h,h1,m,x18,row]
  ·linarith only[abl,Di,ep,x19,p,n0p,aCap,kcap,phiCap,Rlo,comb,h,h1,m,x18,row]
  ·linarith only[abl,Di,p,n0p,aCap,kcap,phiCap,Rlo,comb,h,h1,nb,nm,m,row]
  ·linarith only[abl,Di,p,n0p,vp,za,aCap,kcap,phiCap,Rlo,comb,h,h1,tar,row]
  ·linarith only[abl,Di,p,n0p,aCap,kcap,phiCap,Rlo,comb,h,h1,nc,OZ,m,row]
  ·linarith only[abl,Di,p,n0p,aCap,kcap,phiCap,Rlo,comb,h1,nb,nm,OZ,hh,row]
  ·linarith only[abl,Di,ep,x19,p,n0p,vp,za,aCap,kcap,phiCap,Rlo,h,h1,OZ,row]
 ·linarith only[abl,ep,y,x16,p,n0p,vp,aCap,kcap,phiCap,Rlo,h,h1,more,m]
 ·linarith only[abl,ep,x16,p,n0p,zp,za,aCap,kcap,phiCap,Rlo,comb,h,h1,m]
 ·linarith only[abl,Di,ep,p,n0p,aCap,kcap,phiCap,Rlo,comb,h,h1,x11,more,q2,m]
private theorem jaA (t a k e φ ε z v l n0 n1 ρ T u b ex:ℤ)
  (abl:4*ρ=2097152+4*T) (Di:(1048576+φ)-e= -u)
  (bc:b≤2*t-2) (ep:0≤ex)
  (y:1000000*t+2316888*n0+1158323*n1-1124016*v-98910*z+129*ex<288503*1000000)
  (x5:1000000*t+2284487*n0+1142110*n1-1125920*v-108072*z+117*ex<286390*1000000)
  (x8:1000000*t+2276421*n0+1138094*n1-1113172*v-105408*z+125*ex<286466*1000000)
  (x11:1000000*t+2137647*n0+1068663*n1-1070781*v-129025*z+104*ex<280613*1000000)
  (x19:1000000*t+2336795*n0+1168273*n1-1114047*v-90374*z+119*ex<290797*1000000)
  (neg:1000000*t+2438450*n0+1219161*n1-1153087*v-81240*z<296004287051)
  (ec:ex+3*v≤299639)
  (w:φ+2*ρ+(k+u)≤2*a+6*(k+T)+(k+u)-2*n1+16*l-16*v)
  (p:l=n0+n1) (n0p:0≤ n0) (vp:0≤ v) (zp:0≤ z)
  (aCap:a≤ t) (kcap:k+ε+5≤2*t)
  (phiCap:2*φ+ε+3≤2*t) (Rlo:524288+4*v≤ρ+k+3*l)
  (comb:2097152+2*φ+8*v+z≤2*e+2*k+8*l+a)
  (more:2097152+2*φ+8*v+n1≤2*e+2*k+8*l+a)
  (h:2*a+4*ρ≤e) (h1:e≤2*φ+2*ε-2)
  (akD:uxW.K5I a φ (k+T) (k+u) ρ T u l n1 b z v (t+4*ε-a-2097156-4*T))
  (e75:0≤2*(294*a-851*z+2*φ+2*k+2360*(k+u)+2*(k+T)+2*ρ+10032*l-9014*v)+718*(k-2*ρ))
  (s1:0≤2*a-5*z+(k+u)+ρ+8*l-2*n1) : False:=by
 unfold uxW.K5I at akD
 dsimp only at akD
 rcases akD with (m|m)|(m|m|m|m)|m|(m|m)|m
 ·linarith only[n0p,vp,zp,aCap,kcap,phiCap,more,h,h1,w,neg,m,abl,p]
 ·linarith only[ep,n0p,vp,zp,aCap,kcap,phiCap,more,h,h1,neg,x5,m,abl,p]
 ·linarith only[bc,ep,n0p,aCap,kcap,phiCap,Rlo,comb,h1,y,x19,e75,s1,m,abl,Di,p]
 ·linarith only[ep,n0p,aCap,kcap,phiCap,Rlo,comb,h1,y,x19,e75,s1,m,abl,Di,p]
 ·linarith only[ep,n0p,aCap,kcap,phiCap,Rlo,comb,h,h1,x8,x11,s1,m,abl,Di,p]
 ·linarith only[ep,n0p,aCap,kcap,phiCap,Rlo,h,h1,w,y,x19,s1,m,abl,Di,p]
 ·linarith only[ep,n0p,aCap,kcap,phiCap,Rlo,comb,h,h1,x8,e75,s1,m,abl,Di,p]
 ·linarith only[ep,n0p,aCap,kcap,phiCap,Rlo,more,h,h1,w,neg,y,m,abl,p]
 ·linarith only[ep,n0p,aCap,kcap,phiCap,Rlo,more,h,h1,ec,x11,x19,m,abl,p]
 ·linarith only[ep,n0p,vp,aCap,kcap,phiCap,more,h,h1,w,x5,e75,m,abl,Di,p]
private theorem jaB (t a k e φ ε z v l n0 n1 ρ T u b ex:ℤ)
  (abl:4*ρ=2097152+4*T) (Di:(1048576+φ)-e= -u)
  (bc:b≤2*t-2) (ep:0≤ex)
  (y:1000000*t+2316888*n0+1158323*n1-1124016*v-98910*z+129*ex<288503*1000000)
  (x5:1000000*t+2284487*n0+1142110*n1-1125920*v-108072*z+117*ex<286390*1000000)
  (x8:1000000*t+2276421*n0+1138094*n1-1113172*v-105408*z+125*ex<286466*1000000)
  (x18:1000000*t+2418879*n0+1209322*n1-1118652*v-76475*z+30003*ex<296536*1000000)
  (x10:1000000*t+2434298*n0+1217079*n1-1122903*v-74742*z+31034*ex<297478*1000000)
  (x11:1000000*t+2137647*n0+1068663*n1-1070781*v-129025*z+104*ex<280613*1000000)
  (x16:1000000*t+2446384*n0+1223102*n1-1143624*v-74742*z+147*ex<297683*1000000)
  (x19:1000000*t+2336795*n0+1168273*n1-1114047*v-90374*z+119*ex<290797*1000000)
  (p:l=n0+n1) (n0p:0≤ n0) (n1p:0≤ n1) (vp:0≤ v) (zp:0≤ z)
  (za:z≤a) (aCap:a≤ t) (ecap:0≤ε) (kcap:k+ε+5≤2*t)
  (phiCap:2*φ+ε+3≤2*t) (Rlo:524288+4*v≤ρ+k+3*l)
  (comb:2097152+2*φ+8*v+z≤2*e+2*k+8*l+a)
  (more:2097152+2*φ+8*v+n1≤2*e+2*k+8*l+a)
  (h:2*a+4*ρ≤e) (h1:e≤2*φ+2*ε-2)
  (akD:uxW.K5I a φ (k+T) (k+u) ρ T u l n1 b z v (t+4*ε-a-2097156-4*T))
  (f75:0≤161795*a-229601*z+2*φ+202225*(k+u)+13091*(k+T)+80894*ρ-326704*n1+1000032*l-362424*v)
  (s:0≤3*a-4*k+8*(k+T)+(k+u)+17*l+4*φ-5*v+(t+4*ε-a-2097156-4*T)) : False:=by
 unfold uxW.K5I at akD
 dsimp only at akD
 rcases akD with (m|m)|(m|m|m|m)|m|(m|m)|m
 ·linarith only[m,za,h,vp,zp,aCap,phiCap,h1,p,kcap,ep,abl,Rlo,n0p,x16]
 ·linarith only[m,ecap,za,p,y,n0p,aCap,phiCap,vp,abl,ep,kcap,h1,h,zp]
 ·linarith only[m,h,bc,n0p,kcap,aCap,ep,vp,Di,p,abl,phiCap,h1,comb,x8,Rlo,f75]
 ·linarith only[m,abl,x8,p,ep,phiCap,n0p,comb,Di,vp,h,aCap,h1,Rlo,kcap,f75]
 ·linarith only[m,n0p,comb,p,abl,n1p,aCap,h,za,y,kcap,h1,phiCap,Rlo,ep]
 ·linarith only[m,h,n0p,y,kcap,Di,phiCap,f75,abl,aCap,n1p,h1,za,Rlo,p,ep]
 ·linarith only[m,abl,n0p,h1,h,phiCap,p,Rlo,f75,comb,Di,aCap,x8,kcap,vp,ep]
 ·linarith only[m,n0p,vp,more,h,kcap,x16,phiCap,zp,ep,aCap,p,h1,Rlo,abl]
 ·linarith only[m,zp,aCap,h,x16,h1,comb,n0p,phiCap,ep,za,Rlo,kcap,p,abl]
 ·linarith only[m,phiCap,kcap,h,comb,abl,p,ep,Di,Rlo,aCap,s,n0p,zp,x8,h1]
set_option maxHeartbeats 24000000 in
open uxW in
private theorem lPO (t a k e φ ε z v l n0 n1 ρ T u b ex:ℤ)
  (abl:4*ρ=2097152+4*T) (Di:(1048576+φ)-e= -u)
  (bc:b≤2*t-2) (ep:0≤ex)
  (y:1000000*t+2316888*n0+1158323*n1-1124016*v-98910*z+129*ex<288503*1000000)
  (x5:1000000*t+2284487*n0+1142110*n1-1125920*v-108072*z+117*ex<286390*1000000)
  (x8:1000000*t+2276421*n0+1138094*n1-1113172*v-105408*z+125*ex<286466*1000000)
  (x18:1000000*t+2418879*n0+1209322*n1-1118652*v-76475*z+30003*ex<296536*1000000)
  (x10:1000000*t+2434298*n0+1217079*n1-1122903*v-74742*z+31034*ex<297478*1000000)
  (x11:1000000*t+2137647*n0+1068663*n1-1070781*v-129025*z+104*ex<280613*1000000)
  (x16:1000000*t+2446384*n0+1223102*n1-1143624*v-74742*z+147*ex<297683*1000000)
  (x19:1000000*t+2336795*n0+1168273*n1-1114047*v-90374*z+119*ex<290797*1000000)
  (flat:cPZ t a k T l ε z→cu9 a φ k u ρ T b l n1 v z t ε)
  (bd:Bound a φ k u ρ T l n1 b z v (t+4*ε-a-2097156-4*T))
  (p:l=n0+n1) (n0p:0≤ n0) (n1p:0≤ n1) (vp:0≤ v) (zp:0≤ z)
  (za:z≤a) (aCap:a≤ t) (ecap:0≤ε) (kcap:k+ε+5≤2*t)
  (phiCap:2*φ+ε+3≤2*t) (Rlo:524288+4*v≤ρ+k+3*l)
  (OY:2*a+4*ρ≤ max k e)
  (cmp:e≤φ+t-4∨e≤2*φ+2*ε-2)
  (comb:2097152+2*φ+8*v+z≤2*e+2*k+8*l+a)
  (more:2097152+2*φ+8*v+n1≤2*e+2*k+8*l+a):
  296004287051≤1000000*t+2438450*n0+1219161*n1-1153087*v-81240*z ∨
   (ex+3*v≤299639 → ut2.fIG t n0 n1 v ex z):=by
 rcases le_max_iff.mp OY with h|h
 ·rcases cmp with h1|h1<;>(left; linarith)
 rcases cmp with h1|h1
 ·(left; linarith only[p,n0p,n1p,vp,zp,za,aCap,ecap,kcap,phiCap,Rlo,h,h1,comb,more])
 unfold Bound at bd
 dsimp only at bd
 rcases bd with w|(⟨w,cx79⟩|⟨w,fg,akD⟩)|⟨eq,bR2,(⟨w,OZ⟩|w)|w⟩
 ·(left; linarith only[p,n0p,n1p,zp,aCap,kcap,phiCap,Rlo,h,h1,comb,w,abl,Di])
 ·left;linarith only[abl,Di,p,n0p,vp,za,aCap,kcap,phiCap,Rlo,h,h1,w,cx79]
 ·by_cases ok:296004287051≤1000000*t+2438450*n0+1219161*n1-1153087*v-81240*z
  ·exact .inl ok
  right
  intro ec
  by_cases use81:ut2.uHB81 t n0 n1 v ex z
  ·right;right;right;right;right;right;exact use81
  by_cases hb80:ut2.btj t n0 n1 v ex z
  ·exact (.inr (.inl hb80))
  by_cases hc80:ut2.bAa t n0 n1 v ex z
  ·exact (.inr (.inr (.inl hc80)))
  by_cases hm80:ut2.bPW t n0 n1 v ex z
  ·exact (.inr (.inr (.inr (.inl hm80))))
  by_cases hq80:ut2.cv8 t n0 n1 v ex z
  ·exact (.inr (.inr (.inr (.inr (.inl hq80)))))
  have neg:=lt_of_not_ge ok
  have gl:cPZ t a k T l ε z:=by
   unfold cPZ
   rcases max_choice (t+4*ε-a-2097156) (7+4*T) with mx|mx <;>
    rw[mx] <;> linarith only[p,n0p,n1p,vp,zp,za,aCap,ecap,kcap,phiCap,Rlo,h,h1,comb,more,y,ep,w,abl,Di,bc,ec,neg,x5,x8,x18,x10]
  have lt:=flat gl
  unfold cu9 at lt
  dsimp only at lt
  rcases lt with hit|hit
  ·unfold dy6 at hit
   rcases hit with e75|w75|f75
   ·obtain ⟨e75,s1⟩:=e75;exfalso;exact jaA t a k e φ ε z v l n0 n1 ρ T u b ex abl Di bc ep y x5 x8 x11 x19 neg ec w p n0p vp zp aCap kcap phiCap Rlo comb more h h1 akD e75 s1
   ·exfalso
    rcases max_choice (t+4*ε-a-2097156-4*T) 15 with mx|mx <;>
     rw[mx] at w75 <;> linarith only[p,n0p,n1p,vp,zp,za,aCap,ecap,kcap,phiCap,Rlo,h,h1,comb,more,y,ep,w,abl,Di,bc,ec,neg,x5,x8,x18,w75]
   ·obtain ⟨f75,plus⟩:=f75
    exfalso
    unfold uxW.Data.dy4 at plus
    rcases plus with s|s|s|s
    ·linarith only[ep,n0p,vp,aCap,kcap,phiCap,Rlo,more,h,h1,x11,w,s,abl,Di,p]
    ·unfold ut2.btj at hb80
     push Not at hb80
     linarith only[abl,Di,p,n0p,aCap,kcap,phiCap,Rlo,comb,more,h,h1,f75,s,hb80]

    ·rcases max_choice (t+4*ε-a-2097156-4*T) 31 with mx|mx
     ·rw[mx] at s
      exact jaB t a k e φ ε z v l n0 n1 ρ T u b ex abl Di bc ep y x5 x8 x18 x10 x11 x16 x19 p n0p n1p vp zp za aCap ecap kcap phiCap Rlo comb more h h1 akD f75 s
     ·rw[mx] at s
      linarith only[Rlo,aCap,comb,ep,f75,h,h1,kcap,Di,more,n0p,p,phiCap,abl,s,x5,y,x11,zp,vp,x8,x16,x18,x19,w]
    ·linarith only[Rlo,aCap,comb,ep,f75,h,h1,kcap,Di,more,n0p,p,phiCap,abl,s,x5,y,x11,zp]
  obtain ⟨ap,ng⟩:=hit ⟨by linarith only[p,n0p,n1p,vp,zp,za,aCap,ecap,kcap,phiCap,Rlo,h,h1,comb,more,y,ep,w,abl,Di,bc,ec,neg,x5,x8,x18],by linarith only[bc],by linarith only[p,n0p,n1p,vp,zp,za,aCap,ecap,kcap,phiCap,Rlo,h,h1,comb,more,y,ep,w,abl,Di,bc,ec,neg,x5,x8,x18]⟩
  unfold dAd at ng
  dsimp only at ng
  have alt77:(2*ρ+2*a-(t+φ)≤2*a+4*(k+T)-2*ρ+4*(k+u)-4*n1+28*l-16*v) ∧ uxW.Data.cQZ a φ k (k+T) (k+u) ρ l n1 v z T t ε ∨ (φ+2*ρ+(k+u)-2*(k+T)≤2*(a+(k+T))+5*(k+u)+28*l-4*n1-20*v) ∧ uxW.Data.cQ0 a φ k (k+T) (k+u) ρ l n1 v z t:=by
   by_contra u77
   push Not at u77
   apply ng
   refine ⟨?_,?_,u77.1,.inr ?_,?_⟩
   ·linarith only[ep,n0p,vp,aCap,kcap,phiCap,comb,more,h1,x5,x11,abl,Di,p]
   ·linarith only[Rlo,aCap,ep,h,h1,kcap,Di,n0p,p,phiCap,abl,vp,w,x16,za]
   ·linarith only[abl,Di,ep,x5,x11,p,n0p,vp,aCap,kcap,comb,more,h,h1]
   ·by_cases h77:2*(a+(k+T))+5*(k+u)+28*l-4*n1-20*v<φ+2*ρ+(k+u)-2*(k+T)
    ·exact .inl h77
    exact .inr (u77.2 (le_of_not_gt h77))
  have nb80:1000000*t+2318706*n0+1159278*n1-1111318*v-95195*z≤289195000915:=by
   unfold ut2.btj at hb80;omega
  left
  unfold ut2.eDm
  rcases alt77 with ⟨cg77,ed78⟩|⟨cg77,bound77⟩
  ·unfold uxW.Data.cQZ at ed78
   rcases ed78 with q|⟨q,x81⟩|⟨q,hb79⟩|q|q
   ·exfalso;linarith only[abl,Di,ep,p,n0p,vp,za,aCap,kcap,phiCap,Rlo,comb,h,h1,cg77,q,x18,x19,y]
   ·exfalso;linarith only[x81,q,h1,h,comb,Rlo,phiCap,kcap,aCap,zp,n0p,p,x19,Di,ep,abl]



   ·have hb6:=ihP t a k e φ ε z v l n0 n1 ρ T u b ex abl Di bc ep y x5 x16 x19 p n0p n1p vp zp za aCap ecap kcap phiCap Rlo comb h h1 x8 x11 more neg fg q hb80 hc80 hm80 hq80 akD x18 use81 hb79
    exact hb6.elim
   all_goals exfalso;linarith only[q,ep,y,p,n0p,Di,nb80,aCap,abl,kcap,phiCap,comb,h1,more,Rlo,h,za,vp,x19]




  ·unfold uxW.Data.cQ0 at bound77
   dsimp only at bound77
   rcases bound77 with q|⟨q1,q2⟩|q|q|q|q
   ·exfalso;linarith only[Rlo,aCap,ep,h,h1,kcap,Di,n0p,p,phiCap,abl,vp,x16,za,zp,q]
   ·exfalso;linarith only[abl,Di,p,n0p,vp,aCap,kcap,phiCap,Rlo,comb,h,h1,nb80,q1,q2]
   ·obtain ⟨q,zz79⟩:=q
    unfold uxW.Data.cRd at zz79
    exfalso;linarith only[zz79,h1,h,comb,Rlo,phiCap,kcap,aCap,p,za,x19,n0p,ep,x18,Di,vp]
   ·exfalso;linarith only[abl,Di,p,n0p,aCap,kcap,phiCap,Rlo,comb,h,h1,neg,nb80,cg77,q]
   ·exfalso;linarith only[abl,Di,ep,y,x18,p,n0p,zp,aCap,kcap,phiCap,Rlo,comb,h,h1,q]
   ·exfalso;linarith only[ep,n0p,aCap,kcap,phiCap,Rlo,comb,h,h1,x18,nb80,cg77,q,abl,Di,p]
 ·right
  intro ec
  right;right;right;right;right
  left
  unfold ut2.uR81
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith only[abl,Di,p,n0p,vp,kcap,phiCap,Rlo,more,h,h1,eq,bR2,OZ]
 ·rcases le_max_iff.mp w with r1|r1
  ·rcases le_max_iff.mp r1 with r2|r2
   ·(left; linarith only[p,n0p,n1p,vp,zp,za,aCap,kcap,phiCap,Rlo,h,h1,comb,more,y,ep,eq,bR2,abl,Di,bc,r2])
   (left; linarith only[p,n0p,n1p,vp,zp,za,aCap,kcap,phiCap,Rlo,h,h1,comb,more,y,ep,eq,bR2,abl,Di,bc,r2])
  (left; linarith only[p,n0p,n1p,vp,zp,za,aCap,kcap,phiCap,Rlo,h,h1,comb,more,y,ep,eq,bR2,abl,Di,bc,r1])
 ·rcases le_max_iff.mp w with b1|b1
  ·rcases le_max_iff.mp b1 with b2|b2
   ·(left; linarith only[p,n0p,n1p,vp,zp,za,aCap,ecap,kcap,phiCap,Rlo,h,h1,comb,more,y,ep,eq,bR2,abl,Di,bc,b2])
   (left; linarith only[p,n0p,n1p,vp,zp,za,aCap,ecap,kcap,phiCap,Rlo,h,h1,comb,more,y,ep,eq,bR2,abl,Di,bc,b2])
  (left; linarith only[p,n0p,n1p,vp,zp,za,aCap,ecap,kcap,phiCap,Rlo,h,h1,comb,more,y,x5,ep,eq,bR2,abl,Di,bc,b1])
theorem lPK {D:kA}
  (s:pX D) (p0:s.P0≠0)
  (p q r:K[X]) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (On:Hj (St D)≠0)
  (qd:q.derivative=0) (prod:umN D q=0)
  (R T:E) (Tn:T≠0) (norm:(D.f1.map ji).eval (Ec s)/ji (D.gj 2)=
   (ji jF)^3*R^4+(ji jF)^4*T^4)
  (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<537681)
  (gateI:1000*((D.W_F:ℤ)-5242874)+1360*((D.n0+D.n1:ℕ):ℤ)<337685001+1053*(D.n3:ℤ))
  (short39:1000*((D.W_F:ℤ)-5242874)+1300*(2*(D.n0:ℤ)+(D.n1:ℤ))≤320796000+1197*(D.n3:ℤ))
  (cap: ∀ i,D.k i≤3)
  (aij: ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0):
  ujH D:=by
 let t:ℤ:=(D.W_F:ℤ)-5242874
 let l:ℤ:=(D.n0+D.n1:ℕ)
 let a:ℤ:=(D.gj 2).natDegree
 let Kd:=PE p q r
 let k:=jO Kd
 let E₀:=ji q*Uy s q r
 let e:=jO E₀
 let ε:=max 0 (jO (Ec s)-wY)
 let φ:=jO (Hj (St D))
 let ρ:=jO R
 have bn:D.gj 1≠0:=fun z=> p0 (egZ s z)
 have w0:5242874≤ D.W_F:=by
  have h:=D.hWF_lo
  change 5242875≤ D.W_F+1 at h
  omega
 have w:(wY:ℤ)=1048575:=by decide
 have nRs:=utm bn q qn q2 width On
 have uN:=ukT s p0 q r q2 r2
 have kN:Kd≠0:=ukF s p q r p2 q2 r2
 have EN:E₀≠0:=mul_ne_zero (nz _ qn) uN
 have phiCap:2*φ+ε+3≤2*t:=by
  have u:=u2V s 2 1 q qn q2
  change 2*(q.natDegree:ℤ)+ε≤2*(D.W_F:ℤ)+1-2*(2:ℤ)*wY-2*(1:ℤ)*wY-2*wY at u
  change (q.natDegree:ℤ)=1048576+φ at nRs
  unfold t
  omega
 have kcap:k+ε+5≤2*t:=by
  have h:=u4z s kN p2 q2 r2
  change k+ε+5≤2*((D.W_F:ℤ)+1-5242875) at h
  unfold t
  omega
 have aCap:a≤ t:=by
  have e:=D.uh3 2
  change (D.gj 2).natDegree≤ D.W_F+1-5242875 at e
  unfold a t
  omega
 have ⟨Rn,abl,Rlo⟩:=uxW.lPF s p0 bn p q r qn p2 q2 r2 R T Tn norm cap gateI
 have Rlo':524288+4*(D.n3:ℤ)≤ρ+k+3*l:=Rlo
 have Di:(1048576+φ)-e= -jO (Uy s q r):=by
  unfold e E₀
  rw[EU (nz _ qn) uN,spatialDegree_algebraMap,nRs]
  ring
 have rcap:=djf s r r2
 have cmp:=djh s q r qn uN nRs rcap
 have polar:=l5V s p q r p2 q2 r2 R T Rn norm
 let u:=Uy s q r
 let a₀:=ji (D.gj 2)
 let alW:=((D.gj 2).map jK).roots.toFinset
 let set:=(support (ext Kd) ∪ support (ext u)) ∪
   (support (ext a₀) ∪ (alW ∪ (uqV D∪ui8 D)))
 have ks:=ujZ Kd kN set (Finset.subset_union_left.trans Finset.subset_union_left)
 have us:=ujZ u uN set (Finset.subset_union_right.trans Finset.subset_union_left)
 have ca:support (ext a₀)⊆set:=Finset.subset_union_left.trans Finset.subset_union_right
 have co:alW ∪ (uqV D∪ui8 D)⊆set:=Finset.subset_union_right.trans Finset.subset_union_right
 have three:=u8w D cap set ((Finset.subset_union_left.trans Finset.subset_union_right).trans co)
 have one:=urE D set ((Finset.subset_union_right.trans Finset.subset_union_right).trans co)
 have slots:=umP D set
 have asum:=ujZ a₀ (nz _ D.GV) set ca
 have asum':(∑ x∈set,ord x (ext a₀))=((D.gj 2).natDegree:ℤ):=by
  dsimp only[a₀] at asum
  rw[spatialDegree_algebraMap] at asum
  exact asum
 let z:ℤ:=(sY.denominator (D.gj 2)).natDegree
 let odd (x:L):=ord x (ext a₀)%2
 have osum:(∑ x∈set,odd x)=z:=by
  have h:=unq jK (D.gj 2) D.GV set
   (Finset.subset_union_left.trans co)
  unfold z
  rw[h,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  dsimp only[odd,a₀]
  rw[LD];omega
 have row (x:L) (_:x∈set):
   8*uk3 D x+odd x≤2*ord x (ext Kd)+2*ord x (ext u)+
    8*Fb D x+ord x (ext a₀):=by
  let J:=ext (ukS s p q)
  let i:=Fb D x
  have al:2*max 0 (-ord x J)≤ ord x (ext a₀)-odd x+2*i:=
   frh s bn p q r qn p2 q2 r2 On qd prod R T norm cap x
  have aa:0≤ ord x (ext a₀):=by unfold a₀;rw[LD];positivity
  have ii:i=0∨i=1:=by unfold i Fb;split<;>simp
  change 8*uk3 D x+odd x≤2*ord x (ext Kd)+2*ord x (ext u)+8*i+ord x (ext a₀)
  by_cases tr:x∈uqV D
  ·have ht:uk3 D x=1:=if_pos tr
   have h:4≤ ord x (ext Kd)+max 0 (-ord x J)+ord x (ext u):=
    hHz s p0 bn p q r qn p2 q2 r2 cap aij x tr
   clear * - al ii ht h
   omega
  have ht:uk3 D x=0:=if_neg tr
  have h: -4*i≤ ord x (ext Kd)+max 0 (-ord x J)+ord x (ext u):=
   (ft9 s p0 bn p q r qn p2 q2 r2 R T Tn norm cap x).1
  rcases ii with i0|i1
  ·clear * - al h i0 ht
   omega
  by_cases jp:ord x J<0
  ·have h': -3≤ ord x (ext Kd)+(-ord x J)+ord x (ext u):=
    flj s p0 p q r qn p2 q2 r2 x i1 jp
   clear * - al h' i1 jp ht
   omega
  ·clear * - h aa ht jp i1
   unfold odd at *
   omega
 have aFW (x:L) (hx:x∈set):
   8*uk3 D x+TN D x≤2*ord x (ext Kd)+2*ord x (ext u)+
    8*Fb D x+ord x (ext a₀):=by
  by_cases is1:TN D x=1
  swap
  ·have h:=row x hx
   unfold odd at h
   clear * - h is1
   have z:TN D x=0:=by
    unfold TN at is1 ⊢
    by_cases v:x∈ui8 D
    ·rw[if_pos v] at is1;exact (is1 rfl).elim
    exact if_neg v
   omega
  have i:Fb D x=1:=by
   have h:=(u0v D x).2
   rw[is1] at h
   clear * - h
   unfold Fb at h ⊢
   by_cases v:x∈uxJ D
   ·exact if_pos v
   rw[if_neg v] at h;omega
  have zero:uk3 D x=0:=by
   clear * - is1
   unfold TN at is1
   unfold uk3
   split
   ·rename_i tr
    obtain ⟨j,hj,ej⟩:=Finset.mem_map.mp tr
    obtain ⟨h,hh,eh⟩:=Finset.mem_map.mp (show x∈ui8 D from by by_contra h;rw[if_neg h] at is1;omega)
    have eq:=BinaryIRSProfile.domain.injective ((jK).injective (ej.trans eh.symm))
    have t: D.k j=3:=(Finset.mem_filter.mp hj).2
    have s1:D.k h=1:=(Finset.mem_filter.mp hh).2
    rw[eq] at t
    omega
   rfl
  have al:=frh s bn p q r qn p2 q2 r2 On qd prod R T norm cap x
  have v:=(uxW.hKo s p0 p q r qn p2 q2 r2 x i is1 R T norm cap (by clear * - al i;dsimp only at al;omega)).1
  rw[zero,is1,i]
  exact (by simpa only [mul_zero,zero_add,mul_one,Kd,u,a₀] using v)
 have sum1:=Finset.sum_le_sum aFW
 simp only[Finset.sum_add_distrib,←Finset.mul_sum,ks,us,asum',one,three] at sum1
 change 8*(D.n3:ℤ)+(D.n1:ℤ)≤2*k+2*jO u+8*(∑ x∈set,Fb D x)+a at sum1
 have summed:=Finset.sum_le_sum row
 simp only[Finset.sum_add_distrib,←Finset.mul_sum,ks,us,asum',osum,three] at summed
 change 8*(D.n3:ℤ)+z≤2*k+2*jO u+8*(∑ x∈set,Fb D x)+a at summed
 have combo:2097152+2*φ+8*(D.n3:ℤ)+z≤2*e+2*k+8*l+a:=by
  change (∑ x∈set,Fb D x)≤l at slots
  change (1048576+φ)-e= -jO u at Di
  linarith only[summed,slots,Di]
 have combo1:2097152+2*φ+8*(D.n3:ℤ)+D.n1≤2*e+2*k+8*l+a:=by
  change (∑ x∈set,Fb D x)≤l at slots
  change (1048576+φ)-e= -jO u at Di
  linarith only[sum1,slots,Di]
 by_contra no
 have y:1000000*t+2316888*(D.n0:ℤ)+1158323*(D.n1:ℤ)-1124016*(D.n3:ℤ)-98910*z+
    129*(Ef.HV D:ℤ)<288503*1000000:=by
  apply lt_of_not_ge;intro jR;apply no
  unfold ujH
  iterate 6 right
  exact .inl jR
 have x5:1000000*t+2284487*(D.n0:ℤ)+1142110*(D.n1:ℤ)-1125920*(D.n3:ℤ)-108072*z+117*(Ef.HV D:ℤ)<286390*1000000:=by
  apply lt_of_not_ge;intro jR;apply no
  unfold ujH
  iterate 5 right
  exact .inl jR
 have x8:1000000*t+2276421*(D.n0:ℤ)+1138094*(D.n1:ℤ)-1113172*(D.n3:ℤ)-105408*z+125*(Ef.HV D:ℤ)<286466*1000000:=by
  apply lt_of_not_ge;intro jR;apply no
  unfold ujH
  iterate 8 right
  exact .inl jR
 have x18:1000000*t+2418879*(D.n0:ℤ)+1209322*(D.n1:ℤ)-1118652*(D.n3:ℤ)-76475*z+30003*(Ef.HV D:ℤ)<296536*1000000:=by
  apply lt_of_not_ge;intro jR;apply no
  unfold ujH
  iterate 9 right
  left
  iterate 9 right
  exact .inl jR
 have x10:1000000*t+2434298*(D.n0:ℤ)+1217079*(D.n1:ℤ)-1122903*(D.n3:ℤ)-74742*z+31034*(Ef.HV D:ℤ)<297478*1000000:=by
  apply lt_of_not_ge;intro jR;apply no
  unfold ujH
  iterate 9 right
  left
  iterate 1 right
  exact .inl jR
 have x11:1000000*t+2137647*(D.n0:ℤ)+1068663*(D.n1:ℤ)-1070781*(D.n3:ℤ)-129025*z+104*(Ef.HV D:ℤ)<280613*1000000:=by
  apply lt_of_not_ge;intro jR;apply no
  unfold ujH
  iterate 9 right
  left
  iterate 2 right
  exact .inl jR
 have x16:1000000*t+2446384*(D.n0:ℤ)+1223102*(D.n1:ℤ)-1143624*(D.n3:ℤ)-74742*z+147*(Ef.HV D:ℤ)<297683*1000000:=by
  apply lt_of_not_ge;intro jR;apply no
  unfold ujH
  iterate 9 right
  left
  iterate 7 right
  exact .inl jR
 have x19:1000000*t+2336795*(D.n0:ℤ)+1168273*(D.n1:ℤ)-1114047*(D.n3:ℤ)-90374*z+119*(Ef.HV D:ℤ)<290797*1000000:=by
  apply lt_of_not_ge;intro jR;apply no
  unfold ujH
  iterate 9 right
  left
  iterate 10 right
  exact jR
 obtain ⟨bound,gate75⟩:=uxW.l5l s p0 p q r qn p2 q2 r2 On qd prod R T Tn norm cap Rn aij
 have lval:l=(D.n0:ℤ)+D.n1:=by simp[l]
 rw[←lval] at bound
 have pr:=lPO t a k e φ ε z D.n3 l D.n0 D.n1 ρ _ _ _ _ abl Di
  (di8 bn) (by exact Int.ofNat_nonneg _) y x5 x8 x18 x10 x11 x16 x19 gate75 bound lval
  (by positivity) (by positivity) (by positivity) (by unfold z;positivity)
  (hKm _ D.GV) aCap (le_max_left _ _) kcap phiCap Rlo' polar cmp combo combo1
 rcases pr with pr|ridge
 ·exact no (lPE D aCap gateI short39 pr)
 apply no
 unfold ujH
 iterate 16 right
 right
 exact ridge
end ProximityPrize.SubmissionBinaryLower.ubQ
namespace ProximityPrize.SubmissionBinaryLower.ujB
open Polynomial ubl lY ubQ ucb
open Fl Hv ucZ
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6500
section GenericOddOrder
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
local notation "ι" => (algebraMap F[X] E)
theorem lhy (x:F) {f:E} (fn:f≠0) (hodd:ord x f % 2≠0):
  Hj f≠0∧ord x (Hj f)=ord x f/2:=by
 let U:=Hj f
 let ev:=awj f
 have un:U≠0:=by
  intro z
  have hf:f=ev^2:=by
   have h:=utC f
   change f=ev^2+ι (Polynomial.X:F[X])*U^2 at h
   rw[z,zero_pow (by decide:(2:ℕ)≠0),mul_zero,add_zero] at h
   exact h
  have evn:ev≠0:=fun e=> fn (by rw[hf,e,zero_pow (by decide:(2:ℕ)≠0)])
  have ho:ord x f=2*ord x ev:=by rw[hf,tI x evn 2];norm_num
  omega
 refine ⟨un, ?_⟩
 let s:F:=(frobeniusEquiv F 2).symm x
 have hs:s^2=x:=by
  have h:=frobenius_apply_frobeniusEquiv_symm F 2 x
  rw[frobenius_def] at h
  exact h
 let E₁:E:=ev+ι (Polynomial.C s)*U
 let Xx:F[X]:=Polynomial.X-Polynomial.C x
 have hXx_ne:Xx≠0:=Polynomial.X_sub_C_ne_zero x
 have hXx_ord:ord x (ι Xx)=1:=by
  rw[ord_algebraMap]
  change (Polynomial.rootMultiplicity x (Polynomial.X-Polynomial.C x):ℤ)=1
  rw[Polynomial.rootMultiplicity_X_sub_C]
  simp
 have hιXx_ne:ι Xx≠0:=fun z=> hXx_ne
  ((IsFractionRing.injective F[X] E) (by simpa using z))
 let T₁:E:=ι Xx*U^2
 have hT₁_ne:T₁≠0:=mul_ne_zero hιXx_ne (pow_ne_zero 2 un)
 have hT₁_ord:ord x T₁=1+2*ord x U:=by
  rw[sC x hιXx_ne (pow_ne_zero 2 un),hXx_ord,tI x un 2];norm_num
 have hX_split:(Polynomial.X:F[X])=Xx+Polynomial.C s^2:=by
  dsimp only[Xx]
  rw[← Polynomial.C_pow,hs]
  ring
 have hf_eq:f=E₁^2+T₁:=by
  have h:=utC f
  change f=ev^2+ι (Polynomial.X:F[X])*U^2 at h
  rw[hX_split,map_add,map_pow] at h
  have hsq:E₁^2=ev^2+(ι (Polynomial.C s))^2*U^2:=by
   dsimp only[E₁]
   rw[add_pow_char _ _ 2,mul_pow]
  dsimp only[T₁]
  linear_combination h-hsq
 change ord x U=ord x f/2
 by_cases hE:E₁=0
 ·have hft:f=T₁:=by rw[hf_eq,hE,zero_pow (by decide:(2:ℕ)≠0),zero_add]
  rw[hft,hT₁_ord]
  omega
 ·have hE2_ne:E₁^2≠0:=pow_ne_zero 2 hE
  have hE2_ord:ord x (E₁^2)=2*ord x E₁:=by rw[tI x hE 2];norm_num
  rcases lt_or_gt_of_ne (show ord x (E₁^2)≠ord x T₁ by omega) with hlt | hgt
  ·have ha:=(uiJ x hE2_ne hT₁_ne hlt).2
   rw[← hf_eq,hE2_ord] at ha
   omega
  ·have ha:=(uiJ x hT₁_ne hE2_ne hgt).2
   rw[add_comm,← hf_eq,hT₁_ord] at ha
   omega
theorem lhz (x:F) {f V P Q yn yd nu gamma G:E}
  (fn:f≠0) (pn:P≠0) (qn:Q≠0) (gn:gamma≠0) (Gn:G≠0)
  (g0:ord x gamma=0) (dy:0≤ord x yd)
  (Peq:P=Hj f*yn^2+V*yd^2)
  (Qeq:Q=gamma^2*V+nu^2*Hj f)
  (Geq:G=gamma*yn+nu*yd)
  (hodd:ord x f % 2≠0):
  min (ord x P) (ord x Q)≤ord x f/2+2*ord x G:=by
 obtain ⟨un,hu⟩:=lhy x fn hodd
 have hid:Hj f*G^2=gamma^2*P+yd^2*Q:=by
  rw[Peq,Qeq,Geq,add_pow_char _ _ 2,mul_pow,mul_pow]
  linear_combination -(gamma^2*V*yd^2)*CharTwo.two_eq_zero (R:=E)
 have hUG_ne:Hj f*G^2≠0:=mul_ne_zero un (pow_ne_zero 2 Gn)
 have h1:gamma^2*P=0∨ord x P≤ord x (gamma^2*P):=by
  right
  rw[sC x (pow_ne_zero 2 gn) pn,tI x gn,g0]
  omega
 have h2:yd^2*Q=0∨ord x Q≤ord x (yd^2*Q):=by
  by_cases hyn:yd=0
  ·left;rw[hyn,zero_pow (by decide:(2:ℕ)≠0),zero_mul]
  ·right
   rw[sC x (pow_ne_zero 2 hyn) qn,tI x hyn]
   omega
 have hlo:=uhn x (hid ▸ hUG_ne) h1 h2
 rw[← hid,sC x un (pow_ne_zero 2 Gn),tI x Gn,hu] at hlo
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
attribute [local irreducible] jF
private theorem nz (p:K[X]) (pn:p≠0):ji p≠0:=
 fun z=> pn ((IsFractionRing.injective K[X] E) (by simpa [ji] using z))
theorem l5S {D:kA} {s:pX D}
  {p q:K[X]} {R T:E} (A:CQ s p q R T)
  (qn:q≠0) (Cn:A.aAP≠0) (x:L)
  (hodd:ord x (ext A.lU.next) % 2≠0):
  min (ord x (ext A.P)) (ord x (ext A.Q)) ≤
   ord x (ext A.lU.next)/2+2*ord x (ext (ji A.G)):=by
 let V:=awj A.lU.next+ji (C A.eta)*ji (X:K[X])*Hj A.lU.next
 let f:=ext A.lU.next
 let v:=ext V
 let γ:=ext (ji (C A.gamma))
 let y:=ext (ji A.lU.num)
 let d:=ext (ji A.lU.den)
 let nu:=ext (ji A.nu)
 let g:=ext (ji A.G)
 have fn:f≠0:=(_root_.map_ne_zero ext).mpr A.lU.next_ne
 obtain ⟨pn,Qn,_,_,_,_⟩:=A.hIM Cn x
 have gn:γ≠0:=(_root_.map_ne_zero ext).mpr (nz _ (C_ne_zero.mpr A.gamma_ne))
 have go:ord x γ=0:=uiZ x _
 have dy:0≤ord x d:=by rw[LD];positivity
 have qN:ext (ji q)≠0:=(_root_.map_ne_zero ext).mpr (nz _ qn)
 have hGdef:A.G=C A.gamma*A.lU.num+A.nu*A.lU.den:=by
  unfold CQ.G aDT;exact add_comm _ _
 have Gn:g≠0:=by
  intro z
  have hq:ext (ji q)=f*g^2:=by
   have hw:ji q=A.lU.next*(ji A.G)^2:=A.lU.wronskian
   simpa only [f,g,map_mul,map_pow] using congrArg ext hw
  rw[z,zero_pow (by decide:(2:ℕ)≠0),mul_zero] at hq
  exact qN hq
 have Peq:ext A.P=Hj f*y^2+v*d^2:=by
  have h:A.P=Hj A.lU.next*(ji A.lU.num)^2+V*(ji A.lU.den)^2:=
   eg5 _ _ _ _
  rw[h,map_add,map_mul,map_mul,map_pow,map_pow]
  change ext (Hj A.lU.next)*y^2+v*d^2=_
  rw[← uts]
 have Qeq:ext A.Q=γ^2*v+nu^2*Hj f:=by
  have h:A.Q=(ji (C A.gamma))^2*V+(ji A.nu)^2*Hj A.lU.next:=
   dhu A.loc A.lU.next
  rw[h,map_add,map_mul,map_mul,map_pow,map_pow]
  change γ^2*v+nu^2*ext (Hj A.lU.next)=_
  rw[← uts]
 have Geq:g=γ*y+nu*d:=by
  simpa only [g,γ,y,nu,d,map_add,map_mul] using congrArg (fun u=> ext (ji u)) hGdef
 exact lhz x fn pn Qn gn Gn go dy Peq Qeq Geq hodd
end NativeGlobal311
end ProximityPrize.SubmissionBinaryLower.ujB
namespace ProximityPrize.SubmissionBinaryLower.uxZ
open Polynomial ubl lY ubQ ucb
open Fl Hv ucZ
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
attribute [local irreducible] jF
private theorem nz (p:K[X]) (pn:p≠0):ji p≠0 :=
 fun z => pn ((IsFractionRing.injective K[X] E) (by simpa [ji] using z))
private theorem Mn:ji jF≠0:=nz _ (fun z => by
 have h:=UZ
 rw[z,natDegree_zero] at h
 omega)
private theorem hS1 {a b Q M k u V:G} (x:L) (e m i c:ℤ)
  (bn:b≠0) (me:ord x M=e) (site:i=0∨i=1) (cs:c=0∨c=1)
  (a0:0≤ ord x a) (bH : -i≤ ord x b-e)
  (ab:ord x a+ord x b=ord x M+2*ord x Q)
  (m0:0≤ m) (mC:m+4*c≤2*ord x Q)
  (kC:2*((m+1)/2)-2*i+4*c≤ ord x k)
  (uC : -ord x u≤ max 0 (2*m-ord x Q)+2*i)
  (deep:0< m → V≠0∧ord x V=e-i-m)
  (bd:rationalDerivative (b*V)=0∨2*(e-i)≤ ord x (rationalDerivative (b*V))) :
  6*c≤ ord x k+ord x u+ord x Q+4*i ∧
   5*c+ord x a%2≤ ord x k+ord x u+ord x Q+5*i ∧
   6*c≤ ord x u+3*ord x Q+2*i ∧
   5*c+ord x a%2≤ ord x u+3*ord x Q+3*i:=by
 have h:6*c≤ ord x k+ord x u+ord x Q+4*i:=by
  clear * - mC kC uC m0 cs; omega
 have h₃:6*c≤ ord x u+3*ord x Q+2*i:=by
  clear * - mC uC m0 cs; omega
 have impossible (ii:i=0) (ao:ord x a%2=1) (mm:m=2*ord x Q) (mp:0< m):False:=by
  obtain ⟨vn,vo⟩:=deep mp
  have bv:ord x (b*V)=2*e-ord x a:=by
   rw[sC x bn vn]
   linarith only[ii,mm,vo,ab,me]
  obtain ⟨nd,od⟩:=uq2 x (mul_ne_zero bn vn)
   (by clear * - ao bv; omega)
  have cb:=bd.resolve_left nd
  clear * - cb od ii a0 bv; omega
 have outside:¬ (i=0∧ord x a%2=1∧m=2*ord x Q∧0< m):=fun h => impossible h.1 h.2.1 h.2.2.1 h.2.2.2
 refine ⟨h,?_,h₃,?_⟩
 ·clear * - mC kC uC m0 cs site h ab me a0 bH outside; omega
 ·clear * - mC uC m0 cs site h₃ ab me a0 bH outside; omega
private theorem fB9 {a b Q M k u V:G} (x:L) (e m i c:ℤ)
  (an:a≠0) (bn:b≠0) (qn:Q≠0)
  (site:i=0∨i=1) (cs:c=0∨c=1) (ec:c=0∧e=i∨e=1∧i=0)
  (me:ord x M=e) (bH:e-i+2*c≤ord x b)
  (ab:ord x a+ord x b=ord x M+2*ord x Q)
  (m0:0≤m) (mC:m+4*c≤2*ord x Q)
  (kC:2*((m+1)/2)-2*i+4*c≤ord x k)
  (uC:-ord x u≤ max 0 (2*m-ord x Q)+2*i)
  (deep:0<m→V≠0∧ord x V=e-i-m)
  (identity:Q^2*V=a*rationalDerivative (b*V)+b*rationalDerivative (a*V))
  (ad:rationalDerivative (a*V)=0∨2*c≤ord x (rationalDerivative (a*V)))
  (bd:rationalDerivative (b*V)=0∨2*(e-i)+2*c≤ord x (rationalDerivative (b*V))):
  let delta:=ord x u+3*ord x Q+2*i-6*c
  4*c-2*i≤ord x k ∧ 2*c≤ord x Q ∧ ord x a≤2*ord x Q+i-2*c ∧
  (2*ord x Q≤delta+4*c ∨ 2*ord x Q-ord x a≤delta/2+c ∨ ord x a≤delta/2):=by
 dsimp only
 refine ⟨by omega,by omega,by omega,?_⟩
 let delta:=ord x u+3*ord x Q+2*i-6*c
 by_cases small:2*ord x Q≤delta+4*c
 ·exact Or.inl small
 right
 have dp:0≤delta:=by unfold delta;clear * - m0 mC uC cs;omega
 have mpos:0<m:=by unfold delta at small;clear * - small uC m0 mC cs;omega
 have mlo:2*ord x Q-3*c-delta/2≤m:=by
  unfold delta at small ⊢
  clear * - small uC m0 mC cs
  omega
 obtain ⟨vn,vo⟩:=deep mpos
 have qv:Q^2*V≠0:=mul_ne_zero (pow_ne_zero _ qn) vn
 have low:min (ord x a+2*(e-i)+2*c) (ord x b+2*c)≤ord x (Q^2*V):=by
  by_cases az:rationalDerivative (a*V)=0
  ·have bz:rationalDerivative (b*V)≠0:=by
    intro bz
    rw[identity,az,bz,mul_zero,mul_zero,zero_add] at qv
    exact qv rfl
   rw[identity,az,mul_zero,add_zero,sC x an bz]
   exact (min_le_left _ _).trans (by linarith only[bd.resolve_left bz])
  by_cases bz:rationalDerivative (b*V)=0
  ·rw[identity,bz,mul_zero,zero_add,sC x bn az]
   exact (min_le_right _ _).trans (by linarith only[ad.resolve_left az])
  have tri:=ulG x (mul_ne_zero an bz) (mul_ne_zero bn az) (identity ▸ qv)
  rw[sC x an bz,sC x bn az] at tri
  rw[identity]
  exact (min_le_min (by linarith only[bd.resolve_left bz]) (by linarith only[ad.resolve_left az])).trans tri
 rw[sC x (pow_ne_zero _ qn) vn,tI x qn,vo] at low
 have mm:=min_choice (ord x a+2*(e-i)+2*c) (ord x b+2*c)
 change 2*ord x Q-ord x a≤delta/2+c ∨ ord x a≤delta/2
 rcases mm with mm|mm <;> rw[mm] at low <;> rcases ec with hc|hc <;> omega

theorem fPi {D:kA} {s:pX D} {p q r:K[X]}
  (d:bW4 s p q r) (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0)
  (p2:p ^ 2=(D.gj 2*D.gj 0).derivative)
  (q2:q ^ 2=(D.gj 2*D.gj 1).derivative) (r2:r ^ 2=(D.gj 1*D.gj 0).derivative)
  (cap:∀ i,D.k i≤3)
  (aij:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) (x:L) :
  let k:=ext (PE p q r)
  let u:=ext (Uy s q r)
  let Q:=ext (ji q)
  let a:=ext (ji (D.gj 2))
  let i:=Fb D x
  let c:=PA D x
  (6*c≤ ord x k+ord x u+ord x Q+4*i ∧
   5*c+ord x a%2≤ ord x k+ord x u+ord x Q+5*i ∧
   6*c≤ ord x u+3*ord x Q+2*i ∧
   5*c+ord x a%2≤ ord x u+3*ord x Q+3*i) ∧
  (let delta:=ord x u+3*ord x Q+2*i-6*c
   4*c-2*i≤ord x k ∧ 2*c≤ord x Q ∧ ord x a≤2*ord x Q+i-2*c ∧
   (2*ord x Q≤delta+4*c ∨ 2*ord x Q-ord x a≤delta/2+c ∨ ord x a≤delta/2)) :=by
 let a:=ext (ji (D.gj 2))
 let b:=ext (ji (D.gj 1))
 let M:=ext (ji jF)
 let v:=ext (Ec s)
 let P₀:=ext (ji p)
 let Q₀:=ext (ji q)
 let B₀:=ext (ji r)
 let k:=ext (PE p q r)
 let u:=ext (Uy s q r)
 let i₀:=Fb D x
 let c₀:=PA D x
 have aN:a≠0:=(_root_.map_ne_zero ext).mpr (nz _ D.GV)
 have bN:b≠0:=(_root_.map_ne_zero ext).mpr (nz _ bn)
 have mN:M≠0:=(_root_.map_ne_zero ext).mpr Mn
 have qN:Q₀≠0:=(_root_.map_ne_zero ext).mpr (nz _ qn)
 have kN:k≠0:=(_root_.map_ne_zero ext).mpr (ukF s p q r p2 q2 r2)
 have uN:u≠0:=(_root_.map_ne_zero ext).mpr (ukT s p0 q r q2 r2)
 let l:=ext (ji (C (jF.coeff 1)))
 have ln:l≠0:=(_root_.map_ne_zero ext).mpr (nz _ (C_ne_zero.mpr ue4.2.1))
 have lc:ord x l=0:=uiZ x _
 have ab:l*(a*b)=M*Q₀^2:=by
  simpa only [l,a,b,M,Q₀,map_mul,map_pow] using congrArg (fun z => ext (ji z)) d.q_square
 have abOrd:=congrArg (ord x) ab
 rw[sC x ln (mul_ne_zero aN bN),lc,zero_add,sC x aN bN,
  sC x mN (pow_ne_zero 2 qN),tI x qN] at abOrd
 change ord x a+ord x b=ord x M+2*ord x Q₀ at abOrd
 have cs:c₀=0∨c₀=1:=by unfold c₀ PA; split<;>simp
 have det:M ^ 2*k=P₀ ^ 2+Q₀*B₀:=by
  have h:(ji jF) ^ 2*PE p q r=(ji p) ^ 2+ji q*ji r:=by
   unfold PE
   rw[mul_comm ((ji jF) ^ 2),div_mul_cancel₀ _ (pow_ne_zero _ Mn)]
  simpa only [M,k,P₀,Q₀,B₀,map_mul,map_pow,map_add] using congrArg ext h
 have quo:M ^ 2*u=B₀+Q₀*v ^ 2:=by
  have h:(ji jF) ^ 2*Uy s q r=ji r+ji q*(Ec s) ^ 2:=by
   unfold Uy
   rw[mul_comm ((ji jF) ^ 2),div_mul_cancel₀ _ (pow_ne_zero _ Mn)]
  simpa only [M,u,B₀,Q₀,v,map_mul,map_pow,map_add] using congrArg ext h
 have poll (p:K[X]):0≤ord x (ext (ji p)):=by rw[LD]; positivity
 have a0:0≤ord x a:=poll _
 have b0:0≤ord x b:=poll _
 let shiftedV (y:K):=ext (Ec s+ji (C y))
 have did (y:K):Q₀^2*shiftedV y =
     a*rationalDerivative (b*shiftedV y)+b*rationalDerivative (a*shiftedV y):=by
  simpa only [Q₀,a,b,shiftedV,map_mul,map_add,map_pow,← uh8] using
    congrArg ext (eiR s q q2 y)
 let shiftedP (y:K):=ext (ji (p+q*C y))
 let shiftedR (y:K):=ext (ji (r+q*(C y) ^ 2))
 have off (e:ℤ) (me:ord x M=e) (low:i₀=e) (site:e=0∨e=1) (OT:c₀=0) :
   (6*c₀≤ ord x k+ord x u+ord x Q₀+4*i₀ ∧
   5*c₀+ord x a%2≤ ord x k+ord x u+ord x Q₀+5*i₀ ∧
   6*c₀≤ ord x u+3*ord x Q₀+2*i₀ ∧
   5*c₀+ord x a%2≤ ord x u+3*ord x Q₀+3*i₀) ∧
   (let delta:=ord x u+3*ord x Q₀+2*i₀-6*c₀
    4*c₀-2*i₀≤ord x k ∧ 2*c₀≤ord x Q₀ ∧ ord x a≤2*ord x Q₀+i₀-2*c₀ ∧
    (2*ord x Q₀≤delta+4*c₀ ∨ 2*ord x Q₀-ord x a≤delta/2+c₀ ∨ ord x a≤delta/2)):=by
  have Pv:0≤ord x (P₀ ^ 2*v):=umt s 2 0 p p2 x
  have Qv:0≤ord x (Q₀ ^ 2*v):=umt s 2 1 q q2 x
  have Bv:0≤ord x (B₀ ^ 2*v):=umt s 1 0 r r2 x
  obtain ⟨m,m0,mC,kC,uC,_,_,deep⟩:=fm1 (p:=P₀) (q:=Q₀) (r:=B₀) (V:=v)
   (M:=M) (k:=k) (U:=u) x qN mN kN uN det quo e me (poll _) (poll _) (poll _) Pv Qv Bv
  have bd:=u1m s 1 x
  have ad:=u1m s 2 x
  have hd:=did 0
  rw[show shiftedV 0=v from by simp[shiftedV,v]] at hd
  rw[OT,low]
  refine ⟨hS1 (a:=a) (Q:=Q₀) (k:=k) (u:=u) (V:=v) x e m e 0
   bN me site (Or.inl rfl) a0 (by linarith only[b0]) abOrd m0
   (by simpa using mC) (by simpa using kC) uC
   (by simpa only [sub_self,zero_sub] using deep) (Or.inr (by rw[sub_self,mul_zero]; exact bd)),?_⟩
  exact fB9 x e m e 0 aN bN qN site (Or.inl rfl) (Or.inl ⟨rfl,rfl⟩)
   me (by simpa using b0) abOrd m0 (by simpa using mC) (by simpa using kC) uC (by simpa only [sub_self,zero_sub] using deep) hd
   (Or.inr (by simpa only [mul_zero] using ad)) (Or.inr (by simpa only [sub_self,mul_zero,zero_add] using bd))
 by_cases loc:∃ j:I,x=jK (BinaryIRSProfile.domain j)
 ·obtain ⟨j,ix⟩:=loc
  have me:ord x M=1:=ulo x ⟨j,ix⟩
  have cr:=upg D j x ix
  by_cases hi:2≤D.k j
  ·have low:i₀=0:=by
    unfold i₀ Fb
    apply if_neg
    intro hx
    obtain ⟨i,mi,h⟩:=Finset.mem_map.mp hx
    change jK (BinaryIRSProfile.domain i)=x at h
    have ij:=BinaryIRSProfile.domain.injective ((jK).injective (h.trans ix))
    have jR:=(Finset.mem_filter.mp mi).2
    rw[ij] at jR; omega
   let y:=D.y j
   let yy:=ext (ji (C y))
   have vY:shiftedV y=v+yy:=by simp only[shiftedV,v,yy,map_add]
   have pY:shiftedP y=P₀+Q₀*yy:=by simp only[shiftedP,P₀,Q₀,yy,map_add,map_mul]
   have rY:shiftedR y=B₀+Q₀*yy ^ 2:=by simp only[shiftedR,B₀,Q₀,yy,map_add,map_mul,map_pow]
   obtain ⟨_,e₂,e₃⟩:=uuy Q₀ P₀ B₀ v yy
   have dY:M ^ 2*k=(shiftedP y) ^ 2+Q₀*shiftedR y:=by rw[pY,rY,e₂]; exact det
   have uY:M ^ 2*u=shiftedR y+Q₀*(shiftedV y) ^ 2:=by rw[vY,rY,e₃]; exact quo
   have OT:c₀=(if D.k j=3 then 1 else 0):=cr
   have c0:0 ≤ c₀:=by rw[OT]; split<;>omega
   have co:=dhs s j hi (cap j) (aij j) bn p q r qn p2 q2 r2 x ix
   have co':(shiftedP y=0∨1+2*c₀≤ord x (shiftedP y))∧2*c₀≤ord x Q₀ ∧
     (shiftedR y=0∨2+2*c₀≤ord x (shiftedR y)) ∧
     (shiftedV y≠0 → ord x (shiftedV y)≤0 →
      (shiftedP y=0∨3+4*c₀≤2*ord x (shiftedP y)+ord x (shiftedV y)) ∧
      1+4*c₀≤2*ord x Q₀+ord x (shiftedV y) ∧
       (shiftedR y=0∨5+4*c₀≤2*ord x (shiftedR y)+ord x (shiftedV y))):=by
    rw[OT]; exact co
   obtain ⟨pC,qC,rC,mix⟩:=co'
   obtain ⟨m,m0,mC,kC,uC,_,_,deep⟩:=dhw (p:=shiftedP y) (q:=Q₀)
    (r:=shiftedR y) (V:=shiftedV y) (M:=M) (k:=k) (U:=u)
    x qN mN kN uN dY uY me c₀ c0 pC qC rC mix
   have b1:1≤ord x b:=by
    dsimp only[b]
    rw[ix,LD,← eq_rootMultiplicity_map (jK).injective]
    have d:=(rootMultiplicity_pos bn).mpr (upT j hi)
    omega
   obtain ⟨ad,bd⟩:=u4x s j (cap j)
   have ad':rationalDerivative (a*shiftedV y)=0∨2*c₀≤ord x (rationalDerivative (a*shiftedV y)):=by
    dsimp only[a,shiftedV]
    rw[← map_mul,uh8,ix]
    have d:(2:ℤ)*c₀≤↑(2*D.k j-4:ℕ):=by rw[OT];split <;> omega
    exact uqD _ _ _ (ad.imp_right (d.trans ·))
   have bd':rationalDerivative (b*shiftedV y)=0∨2+2*c₀≤ord x (rationalDerivative (b*shiftedV y)):=by
    dsimp only[b,shiftedV]
    rw[← map_mul,uh8,ix]
    have d:(2:ℤ)+2*c₀≤↑(2*D.k j-2:ℕ):=by rw[OT];split <;> omega
    exact uqD _ _ _ (bd.imp_right (d.trans ·))
   have b3:1+2*c₀≤ord x b:=by
    dsimp only[b]
    rw[ix,LD,← eq_rootMultiplicity_map (jK).injective]
    have h:2*D.k j-3≤(D.gj 1).rootMultiplicity (BinaryIRSProfile.domain j):=
     (le_rootMultiplicity_iff bn).mpr (ujA.ul2 j)
    rw[OT];split <;> omega
   refine ⟨hS1 (a:=a) (Q:=Q₀) (k:=k) (u:=u) (V:=shiftedV y) x 1 m i₀ c₀
    bN me (Or.inl low) cs a0 (by rw[low]; linarith only[b1]) abOrd m0 mC
    (by simpa only [low,mul_zero,sub_zero] using kC)
    (by simpa only [low,mul_zero,add_zero] using uC)
    (by simpa only [low,sub_zero] using deep) (by rw[low];exact bd'.imp_right (by omega)),?_⟩
   exact fB9 x 1 m i₀ c₀ aN bN qN (Or.inl low) cs (Or.inr ⟨rfl,low⟩) me
    (by rw[low]; simpa using b3) abOrd m0 mC
    (by simpa only[low,mul_zero,sub_zero] using kC)
    (by simpa only[low,mul_zero,add_zero] using uC)
    (by simpa only[low,sub_zero] using deep) (did y)
    ad' (by rw[low];simpa using bd')
  ·have low:i₀=1:=by
    unfold i₀ Fb
    apply if_pos
    exact Finset.mem_map.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩,ix.symm⟩
   have OT:c₀=0:=by rw[show c₀=PA D x from rfl,cr,if_neg (by omega)]
   exact off 1 me low (Or.inr rfl) OT
 ·have me:ord x M=0:=usX x loc
  have low:i₀=0:=by
   unfold i₀ Fb
   apply if_neg
   intro h
   obtain ⟨i,_,e⟩:=Finset.mem_map.mp h
   exact loc ⟨i,e.symm⟩
  exact off 0 me low (Or.inl rfl) (u6F D x loc)

theorem hS2 {D:kA} {s:pX D} {p q r:K[X]}
  (d:bW4 s p q r) (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0)
  (p2:p ^ 2=(D.gj 2*D.gj 0).derivative)
  (q2:q ^ 2=(D.gj 2*D.gj 1).derivative) (r2:r ^ 2=(D.gj 1*D.gj 0).derivative)
  (cap:∀ i,D.k i≤3)
  (aij:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) (x:L) :
  let k:=ext (PE p q r)
  let u:=ext (Uy s q r)
  let Q:=ext (ji q)
  let a:=ext (ji (D.gj 2))
  let i:=Fb D x
  let c:=PA D x
  6*c≤ ord x k+ord x u+ord x Q+4*i ∧
   5*c+ord x a%2≤ ord x k+ord x u+ord x Q+5*i ∧
   6*c≤ ord x u+3*ord x Q+2*i ∧
   5*c+ord x a%2≤ ord x u+3*ord x Q+3*i:=by
 exact (fPi d p0 bn qn p2 q2 r2 cap aij x).1
