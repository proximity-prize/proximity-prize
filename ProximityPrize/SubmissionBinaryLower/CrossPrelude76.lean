import ProximityPrize.SubmissionBinaryLower.BPRowsFourFb879
import ProximityPrize.SubmissionBinaryLower.BetaReceiptFourTilt76
import ProximityPrize.SubmissionBinaryLower.BetaReceiptEarlyOther76
import ProximityPrize.SubmissionBinaryLower.TailCapture49
import ProximityPrize.SubmissionBinaryLower.BetaLocal9bStep63
import ProximityPrize.SubmissionBinaryLower.BetaTall52
import ProximityPrize.SubmissionBinaryLower.BetaLocal10Step63
import ProximityPrize.SubmissionBinaryLower.BetaSteep69
import ProximityPrize.SubmissionBinaryLower.BetaPlans76x3
import ProximityPrize.SubmissionBinaryLower.BetaFifteen62
set_option Elab.async false
set_option linter.all false
section ProofsCrossExtra65
namespace ProximityPrize.SubmissionBinaryLower.fmc
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY jF)
open ubi ubw ucq ucZ
open ucK uck ucz LA Sc Sf
open ucb LG BE sY
open MX lY Og
open KW (TB MY qJ)
open BE (jS)
open udj (regular three)
open ueK (exceptional)
open ucg (count ueQ)
open ubx (A linePow)
open udD (G_val)
open Ef (tM HV)
open Fa (GU Da)
open Fe.Gl (tG)
open scoped Classical BigOperators
set_option maxHeartbeats 4900000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
section
private theorem nVU:oN 1048575 2146 14029 2147 = ![2305878,3298942792,0,3459187288650004,5568426737904343939,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private theorem nVK:oN 1048575 2146 14029 14029 = ![27810591,209568312150,0,219748063903032498,2069447533375923412246,0,0,0]:=by
 apply Iq 1048575 2146 14029 2147 5941 0 2146 0 2147 0 0 (by decide) _ _ nVU
 ·intro j hj;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem nVL:oN 1048575 2146 14029 14030 = ![27812737,209598418384,0,219779632545047463,2069890409854751356231,0,0,0]:=by
 rw[show (14030:ℕ)=14029+1 by decide,Xp,nVK]
 decide+kernel
theorem Vi:oN 1048575 2146 14029 16176 = ![30115395,243550726460,1648318994,255381170691502760,2595446904371131366525,26102515859758648681,24893325239036,1769058072210]:=by
 apply Iq 1048575 2146 14029 14030 1073 1 2146 2 2144 2 (-2) (by decide) _ _ nVL
 ·intro j hj;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem nSX:oN 1048575 2145 14025 2146 = ![2303731,3294335330,0,3454356021487085,5558058838572719765,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private theorem nSt:oN 1048575 2145 14025 14026 = ![27792271,209381928470,0,219552626668174085,2067158076047222094365,0,0,0]:=by
 apply Iq 1048575 2145 14025 2146 5940 0 2145 0 2146 0 0 (by decide) _ _ nSX
 ·intro j hj;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem nSy:oN 1048575 2145 14025 16170 = ![30092783,243292625606,1646016336,255110532627823125,2591915991596660484085,26058284465360603720,24851142849280,1765763736880]:=by
 apply Iq 1048575 2145 14025 14026 1072 1 2144 2 2144 2 (-2) (by decide) _ _ nSt
 ·intro j hj;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
theorem VA:oN 1048575 2145 14025 16171 = ![30092783,243292625606,1646016336,255110532627823125,2591915991596660484085,26058284465360603720,24851142849280,1765763736880]:=by
 rw[show (16171:ℕ)=16170+1 by decide,Xp,nSy]
 decide+kernel
private def tT:sN.qZ :=
 ⟨4777,2146,916,1158,386,14029,22613,24270915877,415877307,451485538,451575670,5936200000000000000,true,103138542850,2,
  ⟨true,1278,11175074249,139,103,427743,13143535588,24316512685,0,0⟩,⟨true,1278,11175074249,139,103,427743,13143535588,42062352445,0,0⟩,
  30115395,243550726460,1648318994,255381170691502760,2595446904371131366525,26102515859758648681,24893325239036,1769058072210,
  30092783,243292625606,1646016336,255110532627823125,2591915991596660484085,26058284465360603720,24851142849280,1765763736880,
  39635046807,156886968770163,39620172158,156812640425537,39601975636,156714739164920,46982412250,197840244527297,46924827326,197518154005185,58112846585,264932013416407,58046096371,264529296984555,63596062620,300055360580565,63501783758,299461113281272⟩
abbrev OO:=tT.OO
abbrev KX:=tT.KX
abbrev MC:=tT.MC
private theorem adI:sN.Cert tT :=
 ⟨Vi,VA,(by decide+kernel),(by decide+kernel),(.inr (by decide+kernel)),by decide+kernel,(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel))⟩
private theorem Xj:tT.agN 16960700625 2146 16955457750 2145 17947708697 (-1832) 484 (-1060)=true:=by decide+kernel
private theorem acz:tT.DN 1 5 0 (-4028001747236760484516) 13586212909675516 32857622065578760 16426884963874498 (-15197510835907956) 407946332010008 (-1039582835954586)=true:=by decide+kernel
private theorem acA:tT.DN 1 42 0 (-4028211607486160485314) 13586211796242545 32857775649534770 16427039894373136 (-15196545780449510) 407146606073360 (-1039643738559018)=true:=by decide+kernel
private theorem acB:tT.DN 1 42 37 (-4028423465609398448401) 13586150893638113 32857931732904642 16427195977743008 (-15196587016448974) 407236916320120 (-1039521848151808)=true:=by decide+kernel
private theorem acC:tT.DN 2 10 0 (-8056003485552486315956) 27172425789258249 65715244058380014 32853769891364534 (-30395021638154384) 815892663116004 (-2079165669606514)=true:=by decide+kernel
private theorem acD:tT.DN 2 84 0 (-8056423206051286317552) 27172423562392307 65715551226292034 32854079752361810 (-30393091527237492) 814293211242708 (-2079287474815378)=true:=by decide+kernel
private theorem acE:tT.DN 2 84 74 (-8056846922297762243726) 27172301757183443 65715863393031778 32854391919101554 (-30393173999236420) 814473831736228 (-2079043694000958)=true:=by decide+kernel
theorem abt(q:ℕ)(hq:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0<=n₀)(hn1:0<=n₁)(hv:0<=n₃)(he:0<=E)(hz:0<=tau)
  (plane:t+2*(n₀+n₁)<=537680)(ec:E+3*n₃<=299639)
  (tight42:1000*t+1317*(n₀+n₁)<=324779000+1145*n₃)(upper:t<=434716)(ht:tau<=t)
  (saved:1000000*t+2434298*n₀+1217079*n₁-1122903*n₃-74742*tau+31034*E<297478*1000000)
  (row:296536*1000000<=1000000*t+2418879*n₀+1209322*n₁-1118652*n₃-76475*tau+30003*E):
  MC q t n₀ n₁ n₃ E tau:=by
 refine⟨?_,?_,?_,?_,?_⟩
 ·apply sN.agl Xj;linarith only[row,hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane,saved]
 ·apply sN.agm Xj;linarith only[row,hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane,saved]
 · rcases hq with rfl | rfl
   ·rw [sN.CI acz];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
   ·rw [sN.CI acC];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
 · rcases hq with rfl | rfl
   ·rw [sN.CI acA];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
   ·rw [sN.CI acD];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
 · rcases hq with rfl | rfl
   ·rw [sN.CI acB];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
   ·rw [sN.CI acE];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
theorem Tr{u₀ u₁:I->K}{q:ℕ}(hq:q=1\/q=2)
 (f:Model u₀ u₁ q)(window:Xo f)
 (kcap: ∀ i,f.k i<=3)(hi:f.WF<=5677590)(n3:(three f).card<=99880)
 (d:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) d)
 (S:Finset K)(P:K->K[X])(Az:K->Finset I)
 (native: ∀ z∈S,Nonempty (Hz f z (P z) (Az z)))
 (gap: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
 (pass:MC q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (tM f) d.natDegree):
 PC u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):=ass.Tr adI rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
end
end ProximityPrize.SubmissionBinaryLower.fmc
end ProofsCrossExtra65
section ProofsBetaClose62
section UnitBetaJoint62
namespace ProximityPrize.SubmissionBinaryLower.ufn.Nq
open Polynomial ubl lY lY.kA u1R
open ubQ Fl Hv VE
open BetaKernel.aBJ Fq DE ujy
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxRecDepth 6500
set_option maxHeartbeats 2400000
local notation "Fld" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure Fld
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => algebraMap Fld L
attribute [local irreducible] jF
variable {D:kA}{S:pX D}{p q r:Fld[X]}
variable {data:alJ S p q r}
private theorem m6r:jF=linear (algebraMap BF64 Fld) aou:=by
 have t:=bzq (φ:=C) 21 le_rfl (Polynomial.X:Fld[X])
 rw[by2,upX] at t
 simpa only [linear,eval₂_C_X] using t.symm
private theorem nw7(j:ℕ)(b:j<=20):jF.coeff (2^j)≠0:=by
 rw[m6r,uek]
 apply(_root_.map_ne_zero (algebraMap BF64 Fld)).mpr
 interval_cases j<;>decide+kernel
private theorem m3s(p:Fld[X])(j n:ℕ)(nd:¬ 2^j∣n) :
 (p^(2^j)).coeff n=0:=by
 rw[<-map_iterateFrobenius_expand 2 p j,coeff_map,coeff_expand (by positivity),if_neg nd,map_zero]
private theorem nwa(j i:ℕ)(h:2^i%(2^(j+3):ℕ)=2^(j+2)):2^i=(2:ℕ)^(j+2):=by
 by_cases hi:(j+3<=i)
 ·have hd:(2:ℕ)^(j+3)∣2^i:=pow_dvd_pow _ hi
  rw[Nat.mod_eq_zero_of_dvd hd] at h
  exact False.elim ((ne_of_gt (by positivity:0 < (2:ℕ)^(j+2))) h.symm)
 have lt:(2:ℕ)^i<2^(j+3):=Nat.pow_lt_pow_right (by decide) (by omega)
 simpa only [Nat.mod_eq_of_lt lt] using h
theorem ek8{D:kA}{S:pX D}{p q r:Fld[X]}
  {data:alJ S p q r}(F:aqF data) :
  8*data.e.natDegree+4*F.order<=data.source.natDegree:=by
 let j:ℕ:=F.j
 let k:ℕ:=2^(j+3)
 let b:ℕ:=2^(j+2)
 let m:ℕ:=k*F.e0.natDegree
 have hk:0<k:=by dsimp[k];positivity
 have hb:b<k:=by dsimp[b,k];exact Nat.pow_lt_pow_right (by decide) (by omega)
 have hb0:0<b:=by dsimp[b];positivity
 have total:(b+m)%k=b:=by dsimp[m];rw[Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hb]
 have root:(2^j:ℕ)*8=k:=by dsimp[k];rw[pow_add];rfl
 obtain⟨N,hN⟩:∃ N,N=jF:=⟨_,rfl⟩
 have eq:data.source=N*F.e0^k+F.d0^k:=by
  rw[hN,data.source_form,F.denominator,F.bmp,<-pow_mul,<-pow_mul]
  change _=jF*F.e0^k+F.d0^k
  rw[root]
 have nZ:(F.d0^k).coeff (b+m)=0:=by
  apply m3s
  intro dvd
  have z:=Nat.mod_eq_zero_of_dvd dvd
  change (b+m)%k=0 at z
  omega
 have j20:j+2<=20:=by
  dsimp[j]
  have hj:=F.level_bound
  omega
 have nC:N.coeff b≠0:=by
  change N.coeff (2^(j+2))≠0
  rw[hN]
  exact nw7 (j+2) j20
 have eD:(F.e0^k).natDegree=m:=by rw[natDegree_pow]
 have eC:(F.e0^k).coeff m≠0:=by
  rw[<-eD]
  exact leadingCoeff_ne_zero.mpr (pow_ne_zero _ F.e_nonzero)
 have ns:N.coeff b*(F.e0^k).coeff m≠0:=mul_ne_zero nC eC
 have nzCoeff:(data.source).coeff (b+m)≠0:=by
  rw[eq,coeff_add,nZ,add_zero,coeff_mul]
  rw[Finset.sum_eq_single (b,m)]
  ·exact ns
  · intro x hx ne
    by_contra! nz
    have h₁:N.coeff x.1≠0:=fun h=>nz (by simp[h])
    have h₂:(F.e0^k).coeff x.2≠0:=fun h=>nz (by simp[h])
    have dv:k∣x.2:=by
      by_contra nd
      exact h₂ (m3s _ _ _ nd)
    have eqx:x.1+x.2=b+m:=Finset.mem_antidiagonal.mp hx
    have modx:x.1%k=b:=by
      have q:=congrArg (fun z:ℕ=>z%k) eqx
      rw[total] at q
      simpa only [Nat.add_mod,Nat.mod_eq_zero_of_dvd dv,add_zero,Nat.mod_mod] using q
    rw[hN,m6r] at h₁
    obtain⟨i,hi⟩:=usv _ _ _ h₁
    have ev:x.1=b:=by rw[hi];exact nwa j i (hi ▸ modx)
    have ev₂:x.2=m:=by omega
    exact ne (Prod.ext ev ev₂)
  ·simp[Finset.mem_antidiagonal]
 have eK:data.e.natDegree=(2^j)*F.e0.natDegree:=by rw[F.denominator,natDegree_pow]
 have deg:=le_natDegree_of_ne_zero nzCoeff
 rw[eK]
 change 8*(2^j*F.e0.natDegree)+4*2^j<=data.source.natDegree
 have e:b=4*2^j:=by dsimp[b];rw[pow_add];ring
 rw[show 8*(2^j*F.e0.natDegree)=m from by dsimp only[m];rw[<-root];ring,<-e,Nat.add_comm]
 exact deg
section
variable {F:Type} [Field F] [CharP F 2]
abbrev iWl(S:Source F)(η:BF64 →+* F)(p:F[X]):=
 Frame S 2048 1024 (linear η aoc) (linear η apf) p
theorem i9I(η:BF64 →+* F)(u v M:F[X])
  (un:u≠0)(vn:v≠0)(red:IsCoprime u v)
  (sm:u.natDegree=v.natDegree+1024)
  (eq:M=linear η apf+(linear η aoc)^(2^11)):
  ∃ (S:Source F)(p:F[X]),iWl S η p/\S.J=u/\S.e=v /\
   S.U=M*v^(2^11)+u^(2^11):=by
 let Lp:=linear η apf
 let Hp:=linear η aoc
 let p:=u+Hp*v
 let U:=M*v^(2^11)+u^(2^11)
 let S:Source F:=⟨v,u,U,2^11⟩
 have ej:u=Hp*v+p:=by
  unfold p
  linear_combination -(Hp*v)*CharTwo.two_eq_zero (R:=F[X])
 have eu:U=Lp*v^(2^11)+p^(2^11):=by
  unfold U p
  rw[eq,add_pow_char_pow _ _ 2,mul_pow]
  unfold Lp Hp
  ring
 have dt:Lp.natDegree=1024:=Kt η apf 10 u4E.1 u4E.2
 have ln:Lp≠0:=by intro n;rw[n,natDegree_zero] at dt;omega
 have top:U.natDegree=max (2048*v.natDegree+1024) (2048*p.natDegree):=by
  have d1:(Lp*v^(2^11)).natDegree=2048*v.natDegree+1024:=by
   rw[natDegree_mul ln (pow_ne_zero _ vn),dt,natDegree_pow,add_comm]
   rfl
  have d2:(p^(2^11)).natDegree=2048*p.natDegree:=natDegree_pow _ _
  rw[eu]
  rcases lt_or_gt_of_ne (show (Lp*v^(2^11)).natDegree≠(p^(2^11)).natDegree by omega) with lt|gt
  ·rw[natDegree_add_eq_right_of_natDegree_lt lt,d2,max_eq_right (by omega)]
  ·rw[natDegree_add_eq_left_of_natDegree_lt gt,d1,max_eq_left (by omega)]
 have nz:U≠0:=by intro n;rw[n,natDegree_zero] at top;omega
 have XA:IsCoprime U (v^(2^11)):=by
  have r:IsCoprime (u^(2^11)) (v^(2^11)):=red.pow
  obtain⟨a,b,t⟩:=r
  refine⟨a,b-a*M,?_⟩
  unfold U
  linear_combination t
 exact⟨S,p,⟨rfl,⟨11,rfl⟩,un,vn,nz,red,XA,add_linear _ _,add_linear _ _,ej,eu,sm,top⟩,
  rfl,rfl,rfl⟩
end
theorem i9K:jF.map (algebraMap Fld L) =
  linear ((algebraMap Fld L).comp (algebraMap BF64 Fld)) apf+(linear ((algebraMap Fld L).comp (algebraMap BF64 Fld)) aoc)^(2^11):=by
 have map (xs:List BF64):(linear (algebraMap BF64 Fld) xs).map (algebraMap Fld L) =
   linear ((algebraMap Fld L).comp (algebraMap BF64 Fld)) xs:=by
  have e:(mapRingHom (algebraMap Fld L)).comp (C.comp (algebraMap BF64 Fld)) =
   C.comp ((algebraMap Fld L).comp (algebraMap BF64 Fld)):=by ext;simp
  unfold linear
  have h:=bsz (C.comp (algebraMap BF64 Fld)) (mapRingHom (algebraMap Fld L)) xs (Polynomial.X:Fld[X])
  rw[e] at h
  simpa using h
 rw[cxZ,Polynomial.map_add,Polynomial.map_pow,map,map]
theorem iqs(F:aqF data)(five:8<=F.j) :
    2*(∑ i:I,amX data (uh4 i))<=(data.source.natDegree:ℤ):=by
 let n:=2^(F.j-8)
 obtain⟨dr,er,hd,he0,cr,dr0,er0⟩ :
    ∃ dr er:Fld[X],F.d0^n=dr/\F.e0^n=er/\IsCoprime dr er/\dr≠0/\er≠0 :=
  ⟨_,_,rfl,rfl,F.reduced.pow,pow_ne_zero n F.d_nonzero,pow_ne_zero n F.e_nonzero⟩
 have hh:2^F.j=n*2^8:=by
  dsimp only[n]
  rw[<-pow_add,Nat.sub_add_cancel five]
 have dd:data.d=dr^(2^8):=by rw[F.bmp,hh,pow_mul,hd]
 have ee:data.e=er^(2^8):=by rw[F.denominator,hh,pow_mul,he0]
 let u:=dr.map jK
 let v:=er.map jK
 have un:u≠0:=(Polynomial.map_ne_zero_iff (jK).injective).mpr dr0
 have vn:v≠0:=(Polynomial.map_ne_zero_iff (jK).injective).mpr er0
 have XA:IsCoprime u v:=cr.map (Polynomial.mapRingHom jK)
 have sz:u.natDegree=v.natDegree+1024:=by
  have hh:=data.degree_d
  rw[dd,ee,natDegree_pow,natDegree_pow] at hh
  unfold u v
  rw[natDegree_map,natDegree_map]
  change 256*dr.natDegree=262144+256*er.natDegree at hh
  omega
 obtain⟨P,b,f,ju,ev,src⟩:=i9I _ u v (jF.map jK) un vn XA sz i9K
 have he:P.U=data.source.map jK:=by
  rw[src,data.source_form,ee,dd,Polynomial.map_add,Polynomial.map_mul,
   Polynomial.map_pow,Polynomial.map_pow,Polynomial.map_pow,Polynomial.map_pow,<-pow_mul,<-pow_mul]
  rfl
 let A:Finset I:=Finset.univ.filter fun i=>0<amX data (uh4 i)
 let R:=A.map uh4
 have joint:agz P R:=by
  intro x hx
  obtain⟨i,hi,rfl⟩:=Finset.mem_map.mp hx
  have hm:=(Finset.mem_filter.mp hi).2
  unfold amX at hm
  have hn:data.source.map jK≠0:=by rw[<-he];exact f.un
  have hr:(data.source.map jK).eval (uh4 i)=0:=
   (rootMultiplicity_pos hn).mp (by exact_mod_cast hm)
  have hw:(jF.map jK).eval (uh4 i)=0:=by
   change (jF.map jK).eval (jK (BinaryIRSProfile.domain i))=0
   rw[eval_map_apply,show jF.eval _=0 from ujw i,map_zero]
  have z:=hr
  rw[<-he,src,eval_add,eval_mul,hw,zero_mul,zero_add,eval_pow] at z
  have j:u.eval (uh4 i)=0:=by
   by_contra nz
   exact pow_ne_zero _ nz z
  rw[ju,he,ev]
  refine⟨j,hr,?_⟩
  intro ve
  obtain⟨a,b,eq⟩:=XA
  have h:=congrArg (Polynomial.eval (uh4 i)) eq
  simp [eval_add,eval_mul,j,ve] at h
 have top:=f.top
 change P.U.natDegree=max (2048*P.e.natDegree+1024) (2048*b.natDegree) at top
 have bd:2*R.card<=P.U.natDegree:=by
  by_cases small:P.U.natDegree<=2048
  ·have v:=aju (DE.dHJ _ f (by omega) (by omega)) joint
   omega
  have cap:R.card<=u.natDegree:=by
   by_contra! jR
   apply un
   exact bms u R jR (fun x hx=>by rw[<-ju];exact(joint x hx).1)
  rw[ev] at top
  omega
 rw[he,natDegree_map,show R.card=A.card from Finset.card_map _] at bd
 have sub:(∑ i:I,amX data (uh4 i))<=(A.card:ℤ):=by
  have sep:(data.source.map jK).Separable:=
   (PerfectField.separable_iff_squarefree.mpr data.source_squarefree).map
  calc
   _ <= ∑ i:I,if 0<amX data (uh4 i) then (1:ℤ) else 0:=by
    apply Finset.sum_le_sum
    intro i _
    split_ifs with ht
    ·unfold amX
     exact_mod_cast rootMultiplicity_le_one_of_separable sep (uh4 i)
    exact le_of_not_gt ht
   _=_:=by rw[<- Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
 omega
theorem imO(F:aqF data)(five:5<=F.j) :
    3*(∑ i:I,amX data (uh4 i))<=(data.source.natDegree:ℤ)+4550:=by
 let n:=2^(F.j-5)
 obtain⟨dr,er,hd,he0,cr,dr0,er0⟩ :
    ∃ dr er:Fld[X],F.d0^n=dr/\F.e0^n=er/\IsCoprime dr er/\dr≠0/\er≠0 :=
  ⟨_,_,rfl,rfl,F.reduced.pow,pow_ne_zero n F.d_nonzero,pow_ne_zero n F.e_nonzero⟩
 have hh:2^F.j=n*2^5:=by
  dsimp only[n]
  rw[<-pow_add,Nat.sub_add_cancel five]
 have dd:data.d=dr^(2^5):=by rw[F.bmp,hh,pow_mul,hd]
 have ee:data.e=er^(2^5):=by rw[F.denominator,hh,pow_mul,he0]
 let u:=dr.map jK
 let v:=er.map jK
 have un:u≠0:=(Polynomial.map_ne_zero_iff (jK).injective).mpr dr0
 have vn:v≠0:=(Polynomial.map_ne_zero_iff (jK).injective).mpr er0
 have XA:IsCoprime u v:=cr.map (Polynomial.mapRingHom jK)
 have sz:u.natDegree=v.natDegree+8192:=by
  have hh:=data.degree_d
  rw[dd,ee,natDegree_pow,natDegree_pow] at hh
  unfold u v
  rw[natDegree_map,natDegree_map]
  change 32*dr.natDegree=262144+32*er.natDegree at hh
  omega
 obtain⟨P,b,f,ju,ev,src⟩:=hA9 _ u v (jF.map jK) un vn XA sz ujy.eh6
 have he:P.U=data.source.map jK:=by
  rw[src,data.source_form,ee,dd,Polynomial.map_add,Polynomial.map_mul,
   Polynomial.map_pow,Polynomial.map_pow,Polynomial.map_pow,Polynomial.map_pow,<-pow_mul,<-pow_mul]
  rfl
 let A:Finset I:=Finset.univ.filter fun i=>0<amX data (uh4 i)
 let R:=A.map uh4
 have joint:agz P R:=by
  intro x hx
  obtain⟨i,hi,rfl⟩:=Finset.mem_map.mp hx
  have hm:=(Finset.mem_filter.mp hi).2
  unfold amX at hm
  have hn:data.source.map jK≠0:=by rw[<-he];exact f.un
  have hr:(data.source.map jK).eval (uh4 i)=0:=
   (rootMultiplicity_pos hn).mp (by exact_mod_cast hm)
  have hw:(jF.map jK).eval (uh4 i)=0:=by
   change (jF.map jK).eval (jK (BinaryIRSProfile.domain i))=0
   rw[eval_map_apply,show jF.eval _=0 from ujw i,map_zero]
  have z:=hr
  rw[<-he,src,eval_add,eval_mul,hw,zero_mul,zero_add,eval_pow] at z
  have j:u.eval (uh4 i)=0:=by
   by_contra nz
   exact pow_ne_zero _ nz z
  rw[ju,he,ev]
  refine⟨j,hr,?_⟩
  intro ve
  obtain⟨a,b,eq⟩:=XA
  have h:=congrArg (Polynomial.eval (uh4 i)) eq
  simp [eval_add,eval_mul,j,ve] at h
 have bd:=ML.ekT _ f joint
 rw[he,natDegree_map,show R.card=A.card from Finset.card_map _] at bd
 have sub:(∑ i:I,amX data (uh4 i))<=(A.card:ℤ):=by
  have sep:(data.source.map jK).Separable:=
   (PerfectField.separable_iff_squarefree.mpr data.source_squarefree).map
  calc
   _ <= ∑ i:I,if 0<amX data (uh4 i) then (1:ℤ) else 0:=by
    apply Finset.sum_le_sum
    intro i _
    split_ifs with ht
    ·unfold amX
     exact_mod_cast rootMultiplicity_le_one_of_separable sep (uh4 i)
    exact le_of_not_gt ht
   _=_:=by rw[<- Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
 omega
section
variable {F:Type} [Field F] [CharP F 2]
abbrev frame81(S:Source F)(η:BF64 →+* F)(p:F[X]):=
 Frame S 512 4096 (linear η Os) (linear η Qm) p
theorem make81(η:BF64 →+* F)(u v M:F[X])
  (un:u≠0)(vn:v≠0)(red:IsCoprime u v)
  (sm:u.natDegree=v.natDegree+4096)
  (eq:M=linear η Qm+(linear η Os)^(2^9)):
  ∃ (S:Source F)(p:F[X]),frame81 S η p/\S.J=u/\S.e=v /\
   S.U=M*v^(2^9)+u^(2^9):=by
 let Lp:=linear η Qm
 let Hp:=linear η Os
 let p:=u+Hp*v
 let U:=M*v^(2^9)+u^(2^9)
 let S:Source F:=⟨v,u,U,2^9⟩
 have ej:u=Hp*v+p:=by
  unfold p
  linear_combination -(Hp*v)*CharTwo.two_eq_zero (R:=F[X])
 have eu:U=Lp*v^(2^9)+p^(2^9):=by
  unfold U p
  rw[eq,add_pow_char_pow _ _ 2,mul_pow]
  unfold Lp Hp
  ring
 have dt:Lp.natDegree=256:=Kt η Qm 8 uqC.1 uqC.2
 have ln:Lp≠0:=by intro n;rw[n,natDegree_zero] at dt;omega
 have top:U.natDegree=max (512*v.natDegree+256) (512*p.natDegree):=by
  have d1:(Lp*v^(2^9)).natDegree=512*v.natDegree+256:=by
   rw[natDegree_mul ln (pow_ne_zero _ vn),dt,natDegree_pow,add_comm]
   rfl
  have d2:(p^(2^9)).natDegree=512*p.natDegree:=natDegree_pow _ _
  rw[eu]
  rcases lt_or_gt_of_ne (show (Lp*v^(2^9)).natDegree≠(p^(2^9)).natDegree by omega) with lt|gt
  ·rw[natDegree_add_eq_right_of_natDegree_lt lt,d2,max_eq_right (by omega)]
  ·rw[natDegree_add_eq_left_of_natDegree_lt gt,d1,max_eq_left (by omega)]
 have nz:U≠0:=by intro n;rw[n,natDegree_zero] at top;omega
 have XA:IsCoprime U (v^(2^9)):=by
  have r:IsCoprime (u^(2^9)) (v^(2^9)):=red.pow
  obtain⟨a,b,t⟩:=r
  refine⟨a,b-a*M,?_⟩
  unfold U
  linear_combination t
 exact⟨S,p,⟨rfl,⟨9,rfl⟩,un,vn,nz,red,XA,add_linear _ _,add_linear _ _,ej,eu,sm,top⟩,
  rfl,rfl,rfl⟩
end
theorem mapN81:jF.map (algebraMap Fld L) =
  linear ((algebraMap Fld L).comp (algebraMap BF64 Fld)) Qm+(linear ((algebraMap Fld L).comp (algebraMap BF64 Fld)) Os)^(2^9):=by
 have map (xs:List BF64):(linear (algebraMap BF64 Fld) xs).map (algebraMap Fld L) =
   linear ((algebraMap Fld L).comp (algebraMap BF64 Fld)) xs:=by
  have e:(mapRingHom (algebraMap Fld L)).comp (C.comp (algebraMap BF64 Fld)) =
   C.comp ((algebraMap Fld L).comp (algebraMap BF64 Fld)):=by ext;simp
  unfold linear
  have h:=bsz (C.comp (algebraMap BF64 Fld)) (mapRingHom (algebraMap Fld L)) xs (Polynomial.X:Fld[X])
  rw[e] at h
  simpa using h
 rw[aRl,Polynomial.map_add,Polynomial.map_pow,map,map]
theorem sourceCut81(F:aqF data)(five:6<=F.j) :
    100*(∑ i:I,amX data (uh4 i))<=43000+59*(data.source.natDegree:ℤ):=by
 let n:=2^(F.j-6)
 obtain⟨dr,er,hd,he0,cr,dr0,er0⟩ :
    ∃ dr er:Fld[X],F.d0^n=dr/\F.e0^n=er/\IsCoprime dr er/\dr≠0/\er≠0 :=
  ⟨_,_,rfl,rfl,F.reduced.pow,pow_ne_zero n F.d_nonzero,pow_ne_zero n F.e_nonzero⟩
 have hh:2^F.j=n*2^6:=by
  dsimp only[n]
  rw[<-pow_add,Nat.sub_add_cancel five]
 have dd:data.d=dr^(2^6):=by rw[F.bmp,hh,pow_mul,hd]
 have ee:data.e=er^(2^6):=by rw[F.denominator,hh,pow_mul,he0]
 let u:=dr.map jK
 let v:=er.map jK
 have un:u≠0:=(Polynomial.map_ne_zero_iff (jK).injective).mpr dr0
 have vn:v≠0:=(Polynomial.map_ne_zero_iff (jK).injective).mpr er0
 have XA:IsCoprime u v:=cr.map (Polynomial.mapRingHom jK)
 have sz:u.natDegree=v.natDegree+4096:=by
  have hh:=data.degree_d
  rw[dd,ee,natDegree_pow,natDegree_pow] at hh
  unfold u v
  rw[natDegree_map,natDegree_map]
  change 64*dr.natDegree=262144+64*er.natDegree at hh
  omega
 obtain⟨P,b,f,ju,ev,src⟩:=make81 _ u v (jF.map jK) un vn XA sz mapN81
 have he:P.U=data.source.map jK:=by
  rw[src,data.source_form,ee,dd,Polynomial.map_add,Polynomial.map_mul,
   Polynomial.map_pow,Polynomial.map_pow,Polynomial.map_pow,Polynomial.map_pow,<-pow_mul,<-pow_mul]
  rfl
 let A:Finset I:=Finset.univ.filter fun i=>0<amX data (uh4 i)
 let R:=A.map uh4
 have joint:agz P R:=by
  intro x hx
  obtain⟨i,hi,rfl⟩:=Finset.mem_map.mp hx
  have hm:=(Finset.mem_filter.mp hi).2
  unfold amX at hm
  have hn:data.source.map jK≠0:=by rw[<-he];exact f.un
  have hr:(data.source.map jK).eval (uh4 i)=0:=
   (rootMultiplicity_pos hn).mp (by exact_mod_cast hm)
  have hw:(jF.map jK).eval (uh4 i)=0:=by
   change (jF.map jK).eval (jK (BinaryIRSProfile.domain i))=0
   rw[eval_map_apply,show jF.eval _=0 from ujw i,map_zero]
  have z:=hr
  rw[<-he,src,eval_add,eval_mul,hw,zero_mul,zero_add,eval_pow] at z
  have j:u.eval (uh4 i)=0:=by
   by_contra nz
   exact pow_ne_zero _ nz z
  rw[ju,he,ev]
  refine⟨j,hr,?_⟩
  intro ve
  obtain⟨a,b,eq⟩:=XA
  have h:=congrArg (Polynomial.eval (uh4 i)) eq
  simp [eval_add,eval_mul,j,ve] at h
 have top:=f.top
 change P.U.natDegree=max (512*P.e.natDegree+256) (512*b.natDegree) at top
 by_cases small:P.U.natDegree<=4096
 ·have bd:=aju (DE.f8C _ f small) joint
  rw[he,natDegree_map,show R.card=A.card from Finset.card_map _] at bd
  have sub:(∑ i:I,amX data (uh4 i))<=(A.card:ℤ):=by
   have sep:(data.source.map jK).Separable:=
    (PerfectField.separable_iff_squarefree.mpr data.source_squarefree).map
   calc
    _ <= ∑ i:I,if 0<amX data (uh4 i) then (1:ℤ) else 0:=by
     apply Finset.sum_le_sum
     intro i _
     split_ifs with ht
     ·unfold amX
      exact_mod_cast rootMultiplicity_le_one_of_separable sep (uh4 i)
     exact le_of_not_gt ht
    _=_:=by rw[<- Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  clear*-bd sub
  omega
 have ub:=imO F (by clear*-five;omega)
 rw[he,natDegree_map] at top small
 clear*-ub small top
 rcases max_choice (512*P.e.natDegree+256) (512*b.natDegree) with e|e<;>rw[e] at top<;>omega
section
variable {F:Type} [Field F] [CharP F 2]
abbrev frame128(S:Source F)(η:BF64 →+* F)(p:F[X]):=
 Frame S 1024 2048 (linear η aeK) (linear η aeN) p
theorem make128(η:BF64 →+* F)(u v M:F[X])
  (un:u≠0)(vn:v≠0)(red:IsCoprime u v)
  (sm:u.natDegree=v.natDegree+2048)
  (eq:M=linear η aeN+(linear η aeK)^(2^10)):
  ∃ (S:Source F)(p:F[X]),frame128 S η p/\S.J=u/\S.e=v /\
   S.U=M*v^(2^10)+u^(2^10):=by
 let Lp:=linear η aeN
 let Hp:=linear η aeK
 let p:=u+Hp*v
 let U:=M*v^(2^10)+u^(2^10)
 let S:Source F:=⟨v,u,U,2^10⟩
 have ej:u=Hp*v+p:=by
  unfold p
  linear_combination -(Hp*v)*CharTwo.two_eq_zero (R:=F[X])
 have eu:U=Lp*v^(2^10)+p^(2^10):=by
  unfold U p
  rw[eq,add_pow_char_pow _ _ 2,mul_pow]
  unfold Lp Hp
  ring
 have dt:Lp.natDegree=512:=Kt η aeN 9 u4D.1 u4D.2
 have ln:Lp≠0:=by intro n;rw[n,natDegree_zero] at dt;omega
 have top:U.natDegree=max (1024*v.natDegree+512) (1024*p.natDegree):=by
  have d1:(Lp*v^(2^10)).natDegree=1024*v.natDegree+512:=by
   rw[natDegree_mul ln (pow_ne_zero _ vn),dt,natDegree_pow,add_comm]
   rfl
  have d2:(p^(2^10)).natDegree=1024*p.natDegree:=natDegree_pow _ _
  rw[eu]
  rcases lt_or_gt_of_ne (show (Lp*v^(2^10)).natDegree≠(p^(2^10)).natDegree by omega) with lt|gt
  ·rw[natDegree_add_eq_right_of_natDegree_lt lt,d2,max_eq_right (by omega)]
  ·rw[natDegree_add_eq_left_of_natDegree_lt gt,d1,max_eq_left (by omega)]
 have nz:U≠0:=by intro n;rw[n,natDegree_zero] at top;omega
 have XA:IsCoprime U (v^(2^10)):=by
  have r:IsCoprime (u^(2^10)) (v^(2^10)):=red.pow
  obtain⟨a,b,t⟩:=r
  refine⟨a,b-a*M,?_⟩
  unfold U
  linear_combination t
 exact⟨S,p,⟨rfl,⟨10,rfl⟩,un,vn,nz,red,XA,add_linear _ _,add_linear _ _,ej,eu,sm,top⟩,
  rfl,rfl,rfl⟩
end
theorem mapN128:jF.map (algebraMap Fld L) =
  linear ((algebraMap Fld L).comp (algebraMap BF64 Fld)) aeN+(linear ((algebraMap Fld L).comp (algebraMap BF64 Fld)) aeK)^(2^10):=by
 have map (xs:List BF64):(linear (algebraMap BF64 Fld) xs).map (algebraMap Fld L) =
   linear ((algebraMap Fld L).comp (algebraMap BF64 Fld)) xs:=by
  have e:(mapRingHom (algebraMap Fld L)).comp (C.comp (algebraMap BF64 Fld)) =
   C.comp ((algebraMap Fld L).comp (algebraMap BF64 Fld)):=by ext;simp
  unfold linear
  have h:=bsz (C.comp (algebraMap BF64 Fld)) (mapRingHom (algebraMap Fld L)) xs (Polynomial.X:Fld[X])
  rw[e] at h
  simpa using h
 rw[cxY,Polynomial.map_add,Polynomial.map_pow,map,map]
theorem sourceStrong81(F:aqF data)(five:7<=F.j) :
    5070000*(∑ i:I,amX data (uh4 i))+1000000000<=3780000*(data.source.natDegree:ℤ):=by
 let n:=2^(F.j-7)
 obtain⟨dr,er,hd,he0,cr,dr0,er0⟩ :
    ∃ dr er:Fld[X],F.d0^n=dr/\F.e0^n=er/\IsCoprime dr er/\dr≠0/\er≠0 :=
  ⟨_,_,rfl,rfl,F.reduced.pow,pow_ne_zero n F.d_nonzero,pow_ne_zero n F.e_nonzero⟩
 have hh:2^F.j=n*2^7:=by
  dsimp only[n]
  rw[<-pow_add,Nat.sub_add_cancel five]
 have dd:data.d=dr^(2^7):=by rw[F.bmp,hh,pow_mul,hd]
 have ee:data.e=er^(2^7):=by rw[F.denominator,hh,pow_mul,he0]
 let u:=dr.map jK
 let v:=er.map jK
 have un:u≠0:=(Polynomial.map_ne_zero_iff (jK).injective).mpr dr0
 have vn:v≠0:=(Polynomial.map_ne_zero_iff (jK).injective).mpr er0
 have XA:IsCoprime u v:=cr.map (Polynomial.mapRingHom jK)
 have sz:u.natDegree=v.natDegree+2048:=by
  have hh:=data.degree_d
  rw[dd,ee,natDegree_pow,natDegree_pow] at hh
  unfold u v
  rw[natDegree_map,natDegree_map]
  change 128*dr.natDegree=262144+128*er.natDegree at hh
  omega
 obtain⟨P,b,f,ju,ev,src⟩:=make128 _ u v (jF.map jK) un vn XA sz mapN128
 have he:P.U=data.source.map jK:=by
  rw[src,data.source_form,ee,dd,Polynomial.map_add,Polynomial.map_mul,
   Polynomial.map_pow,Polynomial.map_pow,Polynomial.map_pow,Polynomial.map_pow,<-pow_mul,<-pow_mul]
  rfl
 let A:Finset I:=Finset.univ.filter fun i=>0<amX data (uh4 i)
 let R:=A.map uh4
 have joint:agz P R:=by
  intro x hx
  obtain⟨i,hi,rfl⟩:=Finset.mem_map.mp hx
  have hm:=(Finset.mem_filter.mp hi).2
  unfold amX at hm
  have hn:data.source.map jK≠0:=by rw[<-he];exact f.un
  have hr:(data.source.map jK).eval (uh4 i)=0:=
   (rootMultiplicity_pos hn).mp (by exact_mod_cast hm)
  have hw:(jF.map jK).eval (uh4 i)=0:=by
   change (jF.map jK).eval (jK (BinaryIRSProfile.domain i))=0
   rw[eval_map_apply,show jF.eval _=0 from ujw i,map_zero]
  have z:=hr
  rw[<-he,src,eval_add,eval_mul,hw,zero_mul,zero_add,eval_pow] at z
  have j:u.eval (uh4 i)=0:=by
   by_contra nz
   exact pow_ne_zero _ nz z
  rw[ju,he,ev]
  refine⟨j,hr,?_⟩
  intro ve
  obtain⟨a,b,eq⟩:=XA
  have h:=congrArg (Polynomial.eval (uh4 i)) eq
  simp [eval_add,eval_mul,j,ve] at h
 have top:=f.top
 change P.U.natDegree=max (1024*P.e.natDegree+512) (1024*b.natDegree) at top
 have bd:5070000*R.card+1000000000<=3780000*P.U.natDegree:=by
  by_cases sm:P.U.natDegree<=1024
  ·have v:=aju (DE.jbv _ f (by clear*-top sm;omega) (by clear*-top sm;omega)) joint
   clear*-v top;omega
  by_cases med:P.U.natDegree<=2560
  ·have awT:P.U.natDegree=1536\/P.U.natDegree=2048\/P.U.natDegree=2560:=by clear*-sm med top;omega
   rcases awT with e|e|e
   ·have v:=aju (DE.ljt _ f e).2 joint;clear*-v e;omega
   ·have v:=aju (DE.lju _ f e) joint;clear*-v e;omega
   ·have v:=aju (DE.ljv _ f e).2 joint;clear*-v e;omega
  have cap:R.card<=u.natDegree:=by
   by_contra! jR
   apply un
   exact bms u R jR (fun x hx=>by rw[<-ju];exact(joint x hx).1)
  rw[ev] at top
  clear*-top med cap sz
  have ge:3072<=P.U.natDegree:=by omega
  omega
 rw[he,natDegree_map,show R.card=A.card from Finset.card_map _] at bd
 have sub:(∑ i:I,amX data (uh4 i))<=(A.card:ℤ):=by
  have sep:(data.source.map jK).Separable:=
   (PerfectField.separable_iff_squarefree.mpr data.source_squarefree).map
  calc
   _ <= ∑ i:I,if 0<amX data (uh4 i) then (1:ℤ) else 0:=by
    apply Finset.sum_le_sum
    intro i _
    split_ifs with ht
    ·unfold amX
     exact_mod_cast rootMultiplicity_le_one_of_separable sep (uh4 i)
    exact le_of_not_gt ht
   _=_:=by rw[<- Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
 clear*-bd sub;omega
theorem lZm(F:aqF data)(five:F.j=5) :
  3*(∑ i:I,amX data (uh4 i))<=(data.source.natDegree:ℤ)+4550:=by
 exact imO F five.ge
end ProximityPrize.SubmissionBinaryLower.ufn.Nq
end UnitBetaJoint62
section UnitBetaResult60
section EarlierProof
namespace ProximityPrize.SubmissionBinaryLower.ufn.Nq
open ubQ ubQ.ajb
set_option maxRecDepth 6500
set_option maxHeartbeats 3800000
theorem coW{W A R H Y₀ S U C B n0 n1 v den E i m h:ℤ}{l:ℕ}
 (b:Pl W A R H Y₀ S U C B)
 (invoice:∀ (p:KP)(r:tK),uik p r h l->
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m)
 (level:h=4)(jl:3<=l/\l<=4)(infty:3*A+8*R+S-8*U<=3*W-8):
 tK.paid ulU 3997610 W n0 n1 v den E i m:=by
 have data:=invoice _ _ (gle level jl)
 obtain⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold tK.paid;simp only[tK.total,KP.eval] at data
 linarith only[hm,hu,hy,he,hc,hn,hb,data,infty]
end ProximityPrize.SubmissionBinaryLower.ufn.Nq
end EarlierProof
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubl lY Fl Hv
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1300000
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
local notation "∂" => rationalDerivative
attribute [local irreducible] jF
open ProximityPrize.SubmissionBinaryLower.ufn
open ProximityPrize.SubmissionBinaryLower.ufn.Nq
open VE
namespace ajb
variable {x:L}{A T V W J:G}{a H ρ τ y θ γ u i m:ℤ}{k l:ℕ}
set_option maxHeartbeats 1950000
end ajb
end ProximityPrize.SubmissionBinaryLower.ubQ
namespace ProximityPrize.SubmissionBinaryLower.ufn.Nq
open Polynomial ubl lY lY.kA u1R
open ubQ Fl Hv VE
open ujA sY
open BetaKernel.aBJ ubQ.ajb
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxRecDepth 6500
set_option maxHeartbeats 1950000
set_option linter.unusedSectionVars false
local notation "Fld" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure Fld
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => algebraMap Fld L
attribute [local irreducible] jF
variable {D:kA}{S:pX D}{p q r:Fld[X]}
variable {data:alJ S p q r}{g:Fld}
section
def level(F:aqF data)(D₁:Lab data g):ℕ:=if 2<=F.j then D₁.j else 5
noncomputable def aA0 (F:aqF data)(D₁:Lab data g)(x:L):ℤ:=
 if level F D₁<=4\/D₁.j<=1 then D₁.kO x else 0
theorem gau{F:aqF data}{D₁:Lab data g}{x:L}
 {k:ℕ}{a H ρ τ y t i m:ℤ}
 (B:Site k (level F D₁) a H ρ τ y t (D₁.kO x) i m):
 Site k (level F D₁) a H ρ τ y t (aA0 F D₁ x) i m:=by
 unfold aA0
 split_ifs with hh
 ·exact B
 have h : ¬level F D₁<=4:=fun u=>hh (Or.inl u)
 exact⟨B.kind,B.ha,B.ht,B.intt,B.nn,B.mn,B.one,B.two,B.node,B.low,B.mid,B.z,B.o,B.d,
  B.tri,B.out,(fun ek=>by
   obtain⟨a1,a2,a3,a4,a5,_⟩:=B.extra ek
   exact⟨a1,a2,a3,a4,a5,fun eq=>False.elim (h (by omega))⟩),
  fun e=>False.elim (h e),B.hit,by omega,by omega,fun e=>False.elim (h e),B.ext62,by omega,B.fresh1,by omega,B.node63,by omega,fun e=>False.elim (h e),B.noFour79⟩
theorem label(F:aqF data)(D₁:Lab data g)
 (h:level F D₁<=4):2<=F.j/\level F D₁=D₁.j:=by
 unfold level at *
 split_ifs at *<;>omega
theorem cTT(P:Fld[X])(i:I):
 po P (uh4 i)=(P.rootMultiplicity (BinaryIRSProfile.domain i):ℤ):=by
 unfold po
 rw[show uh4 i=jK (BinaryIRSProfile.domain i) from rfl,
  <-eq_rootMultiplicity_map (jK).injective]
theorem FU(F:aqF data)(D₁:Lab data g)
 (c:g^4=jF.coeff 1)(qn:q≠0)(x:L)(h:level F D₁<=4):
 bdm (level F D₁) (zz (ajn D x) (axB data x) (agn data x) (amX data x))
 (tt (po q x) (agn data x) (amX data x)) (D₁.kO x):=by
 obtain⟨hf,e⟩:=label F D₁ h
 rw[e]
 exact lower F hf c qn D₁ x
theorem cVm(F:aqF data)(D₁:Lab data g)
 (c:g^4=jF.coeff 1)(qn:q≠0):
 (∑ x∈uoo data,aA0 F D₁ x)<=0:=by
 by_cases h:level F D₁<=4\/D₁.j<=1
 ·simp only[aA0,ite_eq_left h]
  apply D₁.sum
  intro x hx
  have aMR (f:L[X])(cover:f.roots.toFinset⊆uoo data):
    f.rootMultiplicity x=0:=by
   rw[<-count_roots]
   exact Multiset.count_eq_zero.mpr (fun i=>hx (cover (Multiset.mem_toFinset.mpr i)))
  have empty:agn data x=0:=by
   have no:¬0<agn data x:=fun hp=>hx (by
    have u:=(egQ data x).mpr hp
    simp only[uoo,Finset.mem_union];tauto)
   have nn:0<=agn data x:=Int.natCast_nonneg _
   omega
  rcases h with h|h
  ·have f:=FU F D₁ c qn x h
   rw[empty] at f
   unfold zz tt po ajn amX axB ord at f
   rw[aMR,aMR,aMR,aMR,aMR] at f
   ·simp only[Nat.cast_zero,zero_add,sub_zero,mul_zero] at f
    exact f.aMR
   all_goals intro y hy;clear*-hy;simp only[uoo,Finset.mem_union];tauto
  have f:=uAuC c qn D₁ x
  rw[empty] at f
  unfold zz tt po ajn amX axB ord at f
  rw[aMR,aMR,aMR,aMR,aMR] at f
  ·simp only[Nat.cast_zero,zero_add,sub_zero,mul_zero] at f
   rcases(by omega:D₁.j=0\/D₁.j=1) with e|e
   ·simpa using f.first e
   ·simpa using f.second e
  all_goals intro y hy;clear*-hy;simp only[uoo,Finset.mem_union];tauto
 simp[aA0,h]
end
section
structure bBa (F:aqF data)(J J₄:Finset I):Prop where
 cap:∀ i,D.k i<=3
 prim:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0
 hit:∀ i,((D.k i=1/\2<=(D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i)) \/
   (D.k i=2/\1<=(D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i))) ->
    2<=(D.gj 1).rootMultiplicity (BinaryIRSProfile.domain i) ->
    (if F.j<=2 then 16 else 32)<=q.rootMultiplicity (BinaryIRSProfile.domain i)->i∈J
 hit₄:∀ i,D.k i=1->2<=(D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i)->
    2<=(D.gj 1).rootMultiplicity (BinaryIRSProfile.domain i)->
    (if F.j<=2 then 16 else 32)<=q.rootMultiplicity (BinaryIRSProfile.domain i)->
    (D.f0.map (evalRingHom (BinaryIRSProfile.domain i))).coeff 4=0->i∈J₄
def HO(J:Finset I)(i:I):ℤ:=if i∈J then 1 else 0
def sample(F:aqF data)(D₁:Lab data g)(x:L)(k:ℕ)(a b:ℤ):Prop:=
 Site k (level F D₁) (ajn D x) (aOT D x) (axB data x) (agn data x)
  (amX data x) (tt (po q x) (agn data x) (amX data x)) (aA0 F D₁ x) a b
theorem aGj(F:aqF data)(D₁:Lab data g)
 (c:g^4=jF.coeff 1)(G:aJM D p q r){J J₄:Finset I}
 (M:bBa F J J₄)(i:I):
 sample F D₁ (uh4 i) (D.k i) (HO J i) (HO J₄ i):=by
 obtain⟨liftY,_,_,_,row,hH3,hpole3,_⟩:=
  cpD data i ((M.cap i).trans (by decide))
   G.middle G.qNonzero G.pSquare G.qSquare G.rSquare
 have pos (hk:D.k i=3):byG D i=1/\0<ctM data i:=
  l5Z data G i hk (M.prim i)
 obtain⟨hL,h0,h3,_⟩:=l1c row (M.cap i) pos hH3 hpole3
 have one:=data.lZz i liftY G.middle row
 have enter (ha:1<=((D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i):ℤ))
   (hh:1<=ord (BinaryIRSProfile.domain i) (ji (D.gj 1)/ji jF))
   (ht:4<=(data.d.rootMultiplicity (BinaryIRSProfile.domain i):ℤ)):
   (if F.j<=2 then 16 else 32)<=q.rootMultiplicity (BinaryIRSProfile.domain i):=by
  have sy:=row.source_order
  have wr:=row.wronskian_order
  split_ifs with sm
  ·clear*-ha hh ht sy wr;split_ifs at sy<;>omega
  have div:=(lXn F sm).trans (F.u45 (uh4 i))
  rw[b9T] at div
  unfold cTO at div
  clear*-ha hh ht sy wr div;split_ifs at sy<;>omega
 have check (ht:0<agn data (uh4 i)):
   po jF (uh4 i)=amX data (uh4 i):=by
  rw[cTT,flf,(dsn i).2,Nat.cast_one]
  rw[b9T] at ht
  exact(row.source_order.trans (ite_eq_left ht)).symm
 have R:=fun h=>ready c G.qNonzero (uh4 i) h (check h)
 have fl:=FU F D₁ c G.qNonzero (uh4 i)
 unfold sample
 apply gau
 simp only[b93,cNk,b9T,flf,cTT] at R fl ⊢
 rw[caa D G.middle]
 refine iNt row (M.cap i) hL h0 h3 (fun hk=>(pos hk).1) hH3 one (gat G i liftY row) D₁
  (fun h=>(label F D₁ h).2) R fl (by unfold HO;split_ifs<;>decide)
  (by unfold HO;split_ifs<;>decide) ?_ ?_ ?_ ?_
 ·intro hk ha hh ht
  have v:=M.hit i (Or.inl ⟨hk,by clear*-ha;omega⟩) (dr2 i G.middle hh)
   (enter (by omega) hh ht)
  simp[HO,v]
 ·intro hk ha hh ht
  have v:=M.hit i (Or.inr ⟨hk,by clear*-ha;omega⟩) (dr2 i G.middle hh)
   (enter ha hh (by omega))
  simp[HO,v]
 ·intro hk ha hh ht hu
  have v:=M.hit₄ i hk (by clear*-ha;omega) (dr2 i G.middle hh)
   (enter (by omega) hh ht) (u0 i hu)
  simp[HO,v]
 ·intro hk ha hh hu
  exact jRj i hk (M.prim i) (by clear*-ha;omega) (dr2 i G.middle hh) (u0 i hu)
theorem outside(F:aqF data)(D₁:Lab data g)
 (c:g^4=jF.coeff 1)(G:aJM D p q r)(x:L)(out:aG5 x):
 sample F D₁ x 4 0 0:=by
 obtain⟨liftY,_,row,hpole⟩:=
  flh data G.middle G.qNonzero G.pSquare G.qSquare G.rSquare x out
 have hpole':agn data x=0->axB data x<0 ->
   bNJ (ajn D x) (u2P D x) (axB data x) (amX data x):=by
  intro ht hr
  have ht0:(data.d.map jK).rootMultiplicity x=0:=by
   unfold agn at ht;exact_mod_cast ht
  exact hpole ht0 hr
 obtain⟨hD,ho,he⟩:=l1a row hpole'
 have check (ht:0<agn data x):po jF x=amX data x:=by
  rw[po,Polynomial.rootMultiplicity_eq_zero (u0m x out),Nat.cast_zero]
  exact(row.source_unit_at_denominator_root ht).symm
 unfold sample
 apply gau
 rw[cNg D G.middle x out]
 exact isS row hpole' (l4Y G x liftY row) hD ho (fun i j k=>(he i j k).1) (hVc G x liftY row) D₁ (fun h=>(label F D₁ h).2)
  (fun h=>ready c G.qNonzero x h (check h)) (FU F D₁ c G.qNonzero x)
end
section
theorem cuP(D:kA)(cap:∀ i,D.k i<=3)(w:tK):
 (∑ i:I,w.node (D.k i))=w.z*D.n0+w.o*D.n1-w.v*D.n3:=by
 have hterm (i:I):w.node (D.k i) =
   (if D.k i=0 then w.z else 0)+(if D.k i=1 then w.o else 0)-
   (if 3<=D.k i then w.v else 0):=by
  have hi:=cap i
  simp only[tK.node,show D.k i=3↔3<=D.k i by omega]
 have hc0:(Finset.univ.filter fun i:I=>D.k i=0).card=D.n0:=by
  unfold kA.n0;congr 1
 have hc1:(Finset.univ.filter fun i:I=>D.k i=1).card=D.n1:=by
  unfold kA.n1;congr 1
 have hc3:(Finset.univ.filter fun i:I=>3<=D.k i).card=D.n3:=by
  unfold kA.n3;congr 1
 simp_rw[hterm]
 rw[Finset.sum_sub_distrib,Finset.sum_add_distrib,
  <-Finset.sum_filter,<-Finset.sum_filter,<-Finset.sum_filter,
  Finset.sum_const,Finset.sum_const,Finset.sum_const,hc0,hc1,hc3]
 simp only[nsmul_eq_mul]
 ring
theorem cvW(D:kA)(w:tK):
 (∑ i:I,w.Qi (D.k i) (ajn D (uh4 i)))=
  w.e*(ujU D).card:=by
 have pt (i:I):w.Qi (D.k i) (ajn D (uh4 i))=
   if D.k i=2/\(D.gj 2).eval (BinaryIRSProfile.domain i)=0 then w.e else 0:=by
  rw[b93]
  have mult:=rootMultiplicity_pos (x:=BinaryIRSProfile.domain i) D.GV
  unfold tK.Qi byG
  simp only[Polynomial.IsRoot] at mult
  have cond:1<=((D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i):ℤ) ↔
    (D.gj 2).eval (BinaryIRSProfile.domain i)=0:=by
   refine Iff.trans ?_ mult
   clear*-mult;omega
  simp only[cond]
 simp only[pt,<-Finset.sum_filter,ujU,Finset.sum_const,nsmul_eq_mul]
 ring
theorem bdj(J:Finset I):(∑ i:I,HO J i)=(J.card:ℤ):=by
 simp[HO,<-Finset.sum_filter]
theorem iDz(F:aqF data)(D₁:Lab data g)
 (c:g^4=jF.coeff 1)(G:aJM D p q r){J J₄:Finset I}
 (M:bBa F J J₄)(p0:S.P0=0)(m21:S.M21≠0):
 Total F.order (level F D₁) (aEP D) D.n0 D.n1 D.n3
   (denominator (D.gj 2)).natDegree (ujU D).card J.card J₄.card:=by
 obtain⟨hsa,hsr,hsτ,hsy,hso⟩:=b90 data
 let s:=uoo data
 have he:8*(data.e.natDegree:ℤ)<=(data.source.natDegree:ℤ):=by
  have:=data.degree_source
  clear*-this;omega
 refine⟨(D.gj 2).natDegree,jO data.R,∑ x∈s,aOT D x,∑ x∈s,amX data x,
  data.source.natDegree,data.e.natDegree,∑ x∈s,max 0 (agn data x-(F.order:ℤ)),∑ x∈s,aA0 F D₁ x,
  ⟨uAiR data G M.cap,(dr9 data G p0 m21).1,hsy,he,hIv F,
   Int.natCast_nonneg _,cVm F D₁ c G.qNonzero,dr8 data G⟩,?_⟩
 intro b w test
 let cost (x:L):ℤ:=b.eval (8*ajn D x+20*axB data x-8*agn data x)
   (aOT D x) (ajn D x) (amX data x) (agn data x)
   (max 0 (agn data x-(F.order:ℤ))) (aA0 F D₁ x)
 let nodes:Finset L:=(Finset.univ:Finset I).map uh4
 let ext:Finset L:=s \ nodes
 have hnodes_sub:nodes⊆s:=by
  intro x hx
  simp only[s,uoo,Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hx))))
 have hs_union:nodes∪ext=s:=Finset.union_sdiff_of_subset hnodes_sub
 have hdisj:Disjoint nodes ext:=Finset.disjoint_sdiff
 have hnode (i:I):
   w.den*(ajn D (uh4 i)%2)+w.Qi (D.k i) (ajn D (uh4 i))<=
   cost (uh4 i)+w.node (D.k i)+(w.i*HO J i+w.m*HO J₄ i):=
  test (aGj F D₁ c G M i) (F.u45 _)
 have hext (x:L)(hx:x∈ext):w.den*(ajn D x%2)<=cost x:=by
  have hout:aG5 x:=fun i hi=>
   (Finset.mem_sdiff.mp hx).2 (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,hi⟩)
  have h:=test (outside F D₁ c G x hout) (F.u45 x)
  simpa [tK.Qi,tK.node,cost] using h
 have hn:=Finset.sum_le_sum (s:=(Finset.univ:Finset I)) (fun i _=>hnode i)
 have hx:=Finset.sum_le_sum (s:=ext) hext
 have hp:(∑ i:I,(w.i*HO J i+w.m*HO J₄ i))=w.i*J.card+w.m*J₄.card:=by
  rw[Finset.sum_add_distrib,<-Finset.mul_sum,<-Finset.mul_sum,bdj,bdj]
 have all:
    (∑ x∈s,w.den*(ajn D x%2))+w.e*(ujU D).card<=
    (∑ x∈s,cost x)+(w.z*D.n0+w.o*D.n1-w.v*D.n3)+(w.i*J.card+w.m*J₄.card):=by
  rw[<-hs_union,Finset.sum_union hdisj,Finset.sum_union hdisj,Finset.sum_map,Finset.sum_map]
  rw[Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
   hp,cvW,cuP D M.cap] at hn
  linarith only[hn,hx]
 unfold s at all
 rw[<-Finset.mul_sum,hso] at all
 simp only[cost,KP.eval,Finset.sum_add_distrib,Finset.sum_sub_distrib,<-Finset.mul_sum] at all
 rw[hsa,hsr,hsτ] at all
 exact all
theorem cVg(F:aqF data)(D₁:Lab data g)
 (c:g^4=jF.coeff 1)(qn:q≠0)(x:L)
 (m:0<agn data x->po jF x=amX data x) :
 aa8 D₁.j (ajn D x) (axB data x) (agn data x) (amX data x)
   (tt (po q x) (agn data x) (amX data x)) (aA0 F D₁ x):=by
 have eq (e:D₁.j<=1):aA0 F D₁ x=D₁.kO x:=by
  exact if_pos (Or.inr e)
 have f:=uAuC c qn D₁ x
 refine⟨⟨?_,f.firstEven,?_,f.secondEven⟩,?_,?_⟩
 ·intro h;rw[eq (by omega)];exact f.first h
 ·intro h;rw[eq (by omega)];exact f.second h
 · intro level ht
   have hp:0<agn data x:=by omega
   exact(ready c qn x hp (m hp)).bag D₁ level ht
 intro hr
 have r:=ready c qn x hr.1 (m hr.1)
 have b:=r.lco D₁ (Int.natCast_nonneg _) hr
 refine⟨b.agX,?_,?_,b.Xd⟩
 ·intro h;rw[eq (by omega)];exact b.first h
 ·intro h;rw[eq (by omega)];exact b.second h
private theorem m2u{x:L}{A V e:FractionRing L[X]}{a m:ℤ}
  (ha:Ge x A a)(hV:Ge x (V+e) (-m))(he:Ge x e 0):
  Ge x (rationalDerivative (A*V)) (min a (a-m)-1):=by
 have p:Ge x (A*(V+e)) (min a (a-m)):=
  (ha.prod hV).aeE (by omega)
 have q:Ge x (A*e) (min a (a-m)):=
  (ha.prod he).aeE (by omega)
 have z:=p.add q
 have eq:A*(V+e)+A*e=A*V:=by
  rw[mul_add,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 rw[eq] at z
 exact z.diff (Or.inl le_rfl)
private theorem m3j{x:L}{V:FractionRing L[X]}{k:ℕ}{a H ρ τ y m:ℤ}
  (budget:0<=m->m<=2*(a+2*ρ)+2-(if k=4 then 0 else ufX k))
  (h:Ge x (rationalDerivative V) (min a (a-m)-1))(g:u9T x V a H ρ τ y):
  aSQ k a H ρ τ y:=by
 intro ht ha hb hc
 have hl:min a (-a-4*ρ-2+(if k=4 then 0 else ufX k))-1<=min a (a-m)-1:=by
  by_cases hm:0<=m
  ·have p:=budget hm
   omega
  ·omega
 exact g ht ha hb hc _ (h.aeE hl)
private theorem itC(G:aJM D p q r)(cap:∀ i,D.k i<=3)(i:I):
  aSQ (D.k i) (ajn D (uh4 i)) (aOT D (uh4 i))
    (axB data (uh4 i)) (agn data (uh4 i)) (amX data (uh4 i)):=by
 obtain⟨liftY,_,_,vn,row,_,_,_⟩:=cpD data i ((cap i).trans (by decide))
   G.middle G.qNonzero G.pSquare G.qSquare G.rSquare
 let x:=BinaryIRSProfile.domain i
 let m:ℤ:= -ord x (Ec S+ji liftY)
 have ha:Ge (uh4 i) (Bk (D.gj 2)) (byG D i):=by
  right
  rw[Bk,extend_algebraMap,ord_algebraMap]
  unfold byG
  rw[show uh4 i=jK x from rfl,<-eq_rootMultiplicity_map (jK).injective]
 have ve:Ge (uh4 i) (extend jK (Ec S)+Bk liftY) (-m):=by
  right
  rw[Bk,<-map_add,show uh4 i=jK x from rfl,aWQ jK x _ vn]
  dsimp[m]
  omega
 have hu:Ge (uh4 i) (Bk liftY) 0:=by
  right
  rw[Bk,extend_algebraMap,ord_algebraMap]
  positivity
 have d:=m2u ha ve hu
 have g:=gat G i liftY row
 rw[b93,caa D G.middle,cNk,b9T,flf]
 apply m3j (m:=m) (V:=zv S) ?_ d g
 intro hn
 have hw:=row.plane_pole hn
 rw[row.determinant_order] at hw
 simpa only[m,x,byG,ctM,if_neg (show D.k i≠4 by have:=cap i;omega)] using hw
theorem iqr(G:aJM D p q r)(x:L)(out:aG5 x):
  aSQ 4 (ajn D x) (aOT D x) (axB data x)
   (agn data x) (amX data x):=by
 obtain⟨liftY,_,row,_⟩:=flh data G.middle G.qNonzero G.pSquare G.qSquare G.rSquare x out
 let e:FractionRing L[X]:=algebraMap L[X] (FractionRing L[X]) liftY
 let m:ℤ:= -ord x (extend jK (Ec S)+e)
 have ha:Ge x (Bk (D.gj 2)) (ajn D x):=(aIV x _ D.GV).ge
 have ve:Ge x (extend jK (Ec S)+e) (-m):=Or.inr (by dsimp[m];omega)
 have hu:Ge x e 0:=by
  right
  rw[show e=algebraMap L[X] (FractionRing L[X]) liftY from rfl,ord_algebraMap]
  positivity
 have d:=m2u ha ve hu
 have g:=hVc G x liftY row
 rw[cNg D G.middle x out]
 apply m3j (k:=4) (m:=m) (V:=zv S) ?_ d g
 intro hn
 have hw:=row.plane_pole
 rw[row.determinant_order] at hw
 rw[if_pos (show (4:ℕ)=4 by rfl),sub_zero]
 change m<=2*(ajn D x+2*axB data x)+2
 have hwb:m<=2*(ajn D x+2*axB data x):=by
  simpa only[m,e,ajn,axB] using hw
 omega
def hUP(p:KP)(r:tK)(h:ℤ)(l j:ℕ):Prop:=
 ∀ {k:ℕ}{a H ρ τ y t φ i m:ℤ},Site k l a H ρ τ y t φ i m->h∣τ ->
 aAa a H ρ τ->aa8 j a ρ τ y t φ->aSQ k a H ρ τ y ->
 r.den*(a%2)+r.Qi k a<=
 p.eval (8*a+20*ρ-8*τ) H a y τ (BG h τ) φ+r.node k+(r.i*i+r.m*m)
def lgK(h A:ℤ)(l j:ℕ)(W n0 n1 v den E i m:ℤ):Prop:=
 ∃ R H Y₀ S U C B:ℤ,Pl W A R H Y₀ S U C B/\8*U+4*h<=S /\
  ∀ (p:KP)(r:tK),hUP p r h l j->
   r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m
theorem lhe(F:aqF data)(D₁:Lab data g)
 (c:g^4=jF.coeff 1)(G:aJM D p q r){J J₄:Finset I}
 (M:bBa F J J₄)(p0:S.P0=0)(m21:S.M21≠0):
 lgK F.order (D.gj 2).natDegree (level F D₁) D₁.j (aEP D) D.n0 D.n1 D.n3
   (denominator (D.gj 2)).natDegree (ujU D).card J.card J₄.card:=by
 obtain⟨hsa,hsr,hsτ,hsy,hso⟩:=b90 data
 let s:=uoo data
 have he:8*(data.e.natDegree:ℤ)<=(data.source.natDegree:ℤ):=by
  have:=data.degree_source
  clear*-this;omega
 refine⟨jO data.R,∑ x∈s,aOT D x,∑ x∈s,amX data x,
  data.source.natDegree,data.e.natDegree,∑ x∈s,BG F.order (agn data x),∑ x∈s,aA0 F D₁ x,
  ⟨uAiR data G M.cap,(dr9 data G p0 m21).1,hsy,he,hU6 F s,
   Int.natCast_nonneg _,cVm F D₁ c G.qNonzero,dr8 data G⟩,by exact_mod_cast ek8 F,?_⟩
 intro b w test
 let cost (x:L):ℤ:=b.eval (8*ajn D x+20*axB data x-8*agn data x)
   (aOT D x) (ajn D x) (amX data x) (agn data x)
   (BG F.order (agn data x)) (aA0 F D₁ x)
 let nodes:Finset L:=(Finset.univ:Finset I).map uh4
 let ext:Finset L:=s \ nodes
 have hnodes_sub:nodes⊆s:=by
  intro x hx
  simp only[s,uoo,Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hx))))
 have hs_union:nodes∪ext=s:=Finset.union_sdiff_of_subset hnodes_sub
 have hdisj:Disjoint nodes ext:=Finset.disjoint_sdiff
 have hnode (i:I):
   w.den*(ajn D (uh4 i)%2)+w.Qi (D.k i) (ajn D (uh4 i))<=
   cost (uh4 i)+w.node (D.k i)+(w.i*HO J i+w.m*HO J₄ i):=
  test (aGj F D₁ c G M i) (F.u45 _) (by
   obtain⟨_,_,_,_,_,_,_,h⟩:=cpD data i ((M.cap i).trans (by decide))
     G.middle G.qNonzero G.pSquare G.qSquare G.rSquare
   rw[b93,cNk,b9T,caa D G.middle]
   exact h) (cVg F D₁ c G.qNonzero _ (by
    intro ht
    have site:=aGj F D₁ c G M i
    unfold sample at site
    have hy:=site.node (M.cap i)
    rw[cTT,(dsn i).2,Nat.cast_one]
    exact(hy.trans (if_pos ht)).symm)) (itC G M.cap i)
 have hext (x:L)(hx:x∈ext):w.den*(ajn D x%2)<=cost x:=by
  have hout:aG5 x:=fun i hi=>
   (Finset.mem_sdiff.mp hx).2 (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,hi⟩)
  obtain⟨_,_,_,_,raw72⟩:=dsv data G.middle G.qNonzero
   G.pSquare G.qSquare G.rSquare x hout
  have OY:aAa (ajn D x) (aOT D x) (axB data x) (agn data x):=by
   rw[cNg D G.middle x hout]
   exact raw72
  have site:=outside F D₁ c G x hout
  have h:=test site (F.u45 x) OY (cVg F D₁ c G.qNonzero x (by
   intro ht
   rw[po,Polynomial.rootMultiplicity_eq_zero (u0m x hout),Nat.cast_zero]
   unfold sample at site
   exact((site.out rfl).2.1 ht).symm)) (iqr G x hout)
  simpa [tK.Qi,tK.node,cost] using h
 have hn:=Finset.sum_le_sum (s:=(Finset.univ:Finset I)) (fun i _=>hnode i)
 have hx:=Finset.sum_le_sum (s:=ext) hext
 have hp:(∑ i:I,(w.i*HO J i+w.m*HO J₄ i))=w.i*J.card+w.m*J₄.card:=by
  rw[Finset.sum_add_distrib,<-Finset.mul_sum,<-Finset.mul_sum,bdj,bdj]
 have all:
    (∑ x∈s,w.den*(ajn D x%2))+w.e*(ujU D).card<=
    (∑ x∈s,cost x)+(w.z*D.n0+w.o*D.n1-w.v*D.n3)+(w.i*J.card+w.m*J₄.card):=by
  rw[<-hs_union,Finset.sum_union hdisj,Finset.sum_union hdisj,Finset.sum_map,Finset.sum_map]
  rw[Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
   hp,cvW,cuP D M.cap] at hn
  linarith only[hn,hx]
 unfold s at all
 rw[<-Finset.mul_sum,hso] at all
 simp only[cost,KP.eval,Finset.sum_add_distrib,Finset.sum_sub_distrib,<-Finset.mul_sum] at all
 rw[hsa,hsr,hsτ] at all
 exact all
set_option maxRecDepth 16000 in
theorem iqt(F:aqF data)(D₁:Lab data g)
 (c:g^4=jF.coeff 1)(G:aJM D p q r){J J₄:Finset I}
 (M:bBa F J J₄)(p0:S.P0=0)(m21:S.M21≠0)
 (EV:8<=F.j)(jl:3<=level F D₁/\level F D₁<=4):
 tK.paid atA 4133743 (aEP D) D.n0 D.n1 D.n3
   (denominator (D.gj 2)).natDegree (ujU D).card J.card J₄.card:=by
 obtain⟨hsa,hsr,hsτ,hsy,hso⟩:=b90 data
 let s:=uoo data
 have he:8*(data.e.natDegree:ℤ)<=(data.source.natDegree:ℤ):=by
  have:=data.degree_source
  clear*-this;omega
 have bnd:Pl (aEP D) (D.gj 2).natDegree (jO data.R)
  (∑ x∈s,aOT D x) (∑ x∈s,amX data x) data.source.natDegree data.e.natDegree
  (∑ x∈s,BG F.order (agn data x)) (∑ x∈s,aA0 F D₁ x):=
  ⟨uAiR data G M.cap,(dr9 data G p0 m21).1,hsy,he,hU6 F s,
   Int.natCast_nonneg _,cVm F D₁ c G.qNonzero,dr8 data G⟩
 have large:256<=(F.order:ℤ):=by
  exact_mod_cast (Nat.pow_le_pow_right (by decide:0<2) EV)
 let b:=ckh
 let w:=atA
 let cost (x:L):ℤ:=b.eval (8*ajn D x+20*axB data x-8*agn data x)
   (aOT D x) (ajn D x) (amX data x) (agn data x)
   (BG F.order (agn data x)) (aA0 F D₁ x)
 let nodes:Finset L:=(Finset.univ:Finset I).map uh4
 let ext:Finset L:=s \ nodes
 have hnodes_sub:nodes⊆s:=by
  intro x hx
  simp only[s,uoo,Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hx))))
 have hs_union:nodes∪ext=s:=Finset.union_sdiff_of_subset hnodes_sub
 have hdisj:Disjoint nodes ext:=Finset.disjoint_sdiff
 have hnode (i:I):
   w.den*(ajn D (uh4 i)%2)+w.Qi (D.k i) (ajn D (uh4 i))<=
   cost (uh4 i)+w.node (D.k i)+(w.i*HO J i+w.m*HO J₄ i)+4599800*amX data (uh4 i):=by
  have pn:aAa (ajn D (uh4 i)) (aOT D (uh4 i)) (axB data (uh4 i)) (agn data (uh4 i)):=by
   obtain⟨_,_,_,_,_,_,_,h⟩:=cpD data i ((M.cap i).trans (by decide))
     G.middle G.qNonzero G.pSquare G.qSquare G.rSquare
   rw[b93,cNk,b9T,caa D G.middle]
   exact h
  simpa only[if_pos (M.cap i)] using fN6 (aGj F D₁ c G M i) jl large (F.u45 _) pn (itC G M.cap i) (by intro e;have:=M.cap i;omega)
 have hext (x:L)(hx:x∈ext):w.den*(ajn D x%2)<=cost x:=by
  have hout:aG5 x:=fun i hi=>
   (Finset.mem_sdiff.mp hx).2 (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,hi⟩)
  obtain⟨_,_,_,poles,raw72⟩:=dsv data G.middle G.qNonzero
   G.pSquare G.qSquare G.rSquare x hout
  have OY:aAa (ajn D x) (aOT D x) (axB data x) (agn data x):=by
   rw[cNg D G.middle x hout]
   exact raw72
  have site:=outside F D₁ c G x hout
  have h:=fN6 site jl large (F.u45 x) OY (iqr G x hout)
    (by intro _ hz neg;rw[cNg D G.middle x hout];exact poles (by unfold agn at hz;exact Nat.cast_eq_zero.mp hz) neg)
  simpa [tK.Qi,tK.node,cost] using h
 have hn:=Finset.sum_le_sum (s:=(Finset.univ:Finset I)) (fun i _=>hnode i)
 have hx:=Finset.sum_le_sum (s:=ext) hext
 have hp:(∑ i:I,(w.i*HO J i+w.m*HO J₄ i))=w.i*J.card+w.m*J₄.card:=by
  rw[Finset.sum_add_distrib,<-Finset.mul_sum,<-Finset.mul_sum,bdj,bdj]
 have hyMark:(∑ i:I,4599800*amX data (uh4 i))=
   4599800*∑ i:I,amX data (uh4 i):=by rw[Finset.mul_sum]
 have all:
    (∑ x∈s,w.den*(ajn D x%2))+w.e*(ujU D).card<=
    (∑ x∈s,cost x)+(w.z*D.n0+w.o*D.n1-w.v*D.n3)+(w.i*J.card+w.m*J₄.card)+4599800*(∑ i:I,amX data (uh4 i)):=by
  rw[<-hs_union,Finset.sum_union hdisj,Finset.sum_union hdisj,Finset.sum_map,Finset.sum_map]
  rw[Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
   Finset.sum_add_distrib,hp,hyMark,cvW,cuP D M.cap] at hn
  linarith only[hn,hx]
 unfold s at all
 rw[<-Finset.mul_sum,hso] at all
 simp only[cost,KP.eval,Finset.sum_add_distrib,Finset.sum_sub_distrib,<-Finset.mul_sum] at all
 rw[hsa,hsr,hsτ] at all
 have source:8*(data.e.natDegree:ℤ)+1024<=data.source.natDegree:=by
  have h:=ek8 F
  clear*-h large
  omega
 exact iMi bnd (iqs F EV) source all
set_option maxRecDepth 16000 in
theorem sourceMid81(F:aqF data)(D₁:Lab data g)
 (c:g^4=jF.coeff 1)(G:aJM D p q r){J J₄:Finset I}
 (M:bBa F J J₄)(p0:S.P0=0)(m21:S.M21≠0)
 (EV:6<=F.j)(small:F.j<=7)(jl:3<=level F D₁/\level F D₁<=4):
 tK.paid atA 4133743 (aEP D) D.n0 D.n1 D.n3
   (denominator (D.gj 2)).natDegree (ujU D).card J.card J₄.card:=by
 obtain⟨hsa,hsr,hsτ,hsy,hso⟩:=b90 data
 let s:=uoo data
 have he:8*(data.e.natDegree:ℤ)<=(data.source.natDegree:ℤ):=by
  have:=data.degree_source
  clear*-this;omega
 have bnd:Pl (aEP D) (D.gj 2).natDegree (jO data.R)
  (∑ x∈s,aOT D x) (∑ x∈s,amX data x) data.source.natDegree data.e.natDegree
  (∑ x∈s,BG F.order (agn data x)) (∑ x∈s,aA0 F D₁ x):=
  ⟨uAiR data G M.cap,(dr9 data G p0 m21).1,hsy,he,hU6 F s,
   Int.natCast_nonneg _,cVm F D₁ c G.qNonzero,dr8 data G⟩
 have large:(F.order:ℤ)=64\/(F.order:ℤ)=128:=by
  have v:F.j=6\/F.j=7:=by omega
  unfold aqF.order
  rcases v with h|h<;>rw[h]<;>decide
 let b:=mid81 F.order
 let w:=atA
 let cost (x:L):ℤ:=b.eval (8*ajn D x+20*axB data x-8*agn data x)
   (aOT D x) (ajn D x) (amX data x) (agn data x)
   (BG F.order (agn data x)) (aA0 F D₁ x)
 let nodes:Finset L:=(Finset.univ:Finset I).map uh4
 let ext:Finset L:=s \ nodes
 have hnodes_sub:nodes⊆s:=by
  intro x hx
  simp only[s,uoo,Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hx))))
 have hs_union:nodes∪ext=s:=Finset.union_sdiff_of_subset hnodes_sub
 have hdisj:Disjoint nodes ext:=Finset.disjoint_sdiff
 have hnode (i:I):
   w.den*(ajn D (uh4 i)%2)+w.Qi (D.k i) (ajn D (uh4 i))<=
   cost (uh4 i)+w.node (D.k i)+(w.i*HO J i+w.m*HO J₄ i)+(nodeMid81 F.order)*amX data (uh4 i):=by
  have pn:aAa (ajn D (uh4 i)) (aOT D (uh4 i)) (axB data (uh4 i)) (agn data (uh4 i)):=by
   obtain⟨_,_,_,_,_,_,_,h⟩:=cpD data i ((M.cap i).trans (by decide))
     G.middle G.qNonzero G.pSquare G.qSquare G.rSquare
   rw[b93,cNk,b9T,caa D G.middle]
   exact h
  simpa only[if_pos (M.cap i)] using midSite81 (aGj F D₁ c G M i) jl large (F.u45 _) pn (itC G M.cap i) (by intro e;have:=M.cap i;omega)
 have hext (x:L)(hx:x∈ext):w.den*(ajn D x%2)<=cost x:=by
  have hout:aG5 x:=fun i hi=>
   (Finset.mem_sdiff.mp hx).2 (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,hi⟩)
  obtain⟨_,_,_,poles,raw72⟩:=dsv data G.middle G.qNonzero
   G.pSquare G.qSquare G.rSquare x hout
  have OY:aAa (ajn D x) (aOT D x) (axB data x) (agn data x):=by
   rw[cNg D G.middle x hout]
   exact raw72
  have site:=outside F D₁ c G x hout
  have h:=midSite81 site jl large (F.u45 x) OY (iqr G x hout)
    (by intro _ hz neg;rw[cNg D G.middle x hout];exact poles (by unfold agn at hz;exact Nat.cast_eq_zero.mp hz) neg)
  simpa [tK.Qi,tK.node,cost] using h
 have hn:=Finset.sum_le_sum (s:=(Finset.univ:Finset I)) (fun i _=>hnode i)
 have hx:=Finset.sum_le_sum (s:=ext) hext
 have hp:(∑ i:I,(w.i*HO J i+w.m*HO J₄ i))=w.i*J.card+w.m*J₄.card:=by
  rw[Finset.sum_add_distrib,<-Finset.mul_sum,<-Finset.mul_sum,bdj,bdj]
 have hyMark:(∑ i:I,(nodeMid81 F.order)*amX data (uh4 i))=
   (nodeMid81 F.order)*∑ i:I,amX data (uh4 i):=by rw[Finset.mul_sum]
 have all:
    (∑ x∈s,w.den*(ajn D x%2))+w.e*(ujU D).card<=
    (∑ x∈s,cost x)+(w.z*D.n0+w.o*D.n1-w.v*D.n3)+(w.i*J.card+w.m*J₄.card)+(nodeMid81 F.order)*(∑ i:I,amX data (uh4 i)):=by
  rw[<-hs_union,Finset.sum_union hdisj,Finset.sum_union hdisj,Finset.sum_map,Finset.sum_map]
  rw[Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
   Finset.sum_add_distrib,hp,hyMark,cvW,cuP D M.cap] at hn
  linarith only[hn,hx]
 unfold s at all
 rw[<-Finset.mul_sum,hso] at all
 simp only[cost,KP.eval,Finset.sum_add_distrib,Finset.sum_sub_distrib,<-Finset.mul_sum] at all
 rw[hsa,hsr,hsτ] at all
 have source:8*(data.e.natDegree:ℤ)+256<=data.source.natDegree:=by
  have h:=ek8 F
  clear*-h large;omega
 have jS:midCut81 F.order (∑ i:I,amX data (uh4 i)) data.source.natDegree:=by
  unfold midCut81
  split_ifs with h
  ·exact sourceCut81 F EV
  refine sourceStrong81 F ?_
  by_contra! low
  have eq:F.j=6:=by omega
  apply h;rw[aqF.order,eq];rfl
 exact costMid81 bnd jS source all
open ucb ucg udD udj ucZ Fa ucK Ef
local notation "K" => BinaryIRSProfile.Field
theorem fz8{D:kA}{S:pX D}{p q r:K[X]}
  (data:alJ S p q r)(G:aJM D p q r)
  (p0:S.P0=0)(m21:S.M21≠0):
  2*((ujU D).card:ℤ)<=((D.gj 2).natDegree:ℤ)+(denominator (D.gj 2)).natDegree:=by
 let w:Nq.tK:=⟨0,0,0,0,0,2,0⟩
 have nodes:(Finset.univ:Finset I).map uh4⊆uoo data:=by
  intro x hx
  simp only[uoo,Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hx))))
 have hn (i:I):
   w.Qi (D.k i) (ajn D (uh4 i))<=
     ajn D (uh4 i)+ajn D (uh4 i)%2:=by
  have ha:0<=ajn D (uh4 i):=Int.natCast_nonneg _
  unfold Nq.tK.Qi
  dsimp [w]
  split_ifs<;>omega
 have hsum:=Finset.sum_le_sum (s:=(Finset.univ:Finset I)) (fun i _=>hn i)
 have hb:=Finset.sum_le_sum_of_subset_of_nonneg nodes
   (fun x _ _=>show 0<=ajn D x+ajn D x%2 from by
    have ha:0<=ajn D x:=Int.natCast_nonneg _
    omega)
 rw[Finset.sum_map] at hb
 have hs:=hsum.trans hb
 rw[Nq.cvW,Finset.sum_add_distrib] at hs
 obtain⟨ha,_,_,_,ho⟩:=b90 data
 rw[ha,ho] at hs
 change 2*((ujU D).card:ℤ)<=_ at hs
 exact hs
theorem iMV{u₀ u₁:I->K}{q:ℕ}{f:Model u₀ u₁ q}
  {z:K}{P:K[X]}{Az:Finset I}(d:Hz f z P Az)
  (cap:∀ i,f.k i<=3)(many:ueX.GJ<=Az.card):
  G_val f.WF f.k Az<=(f.WF:ℤ)-5242874+4*count f.k 0+2*count f.k 1-
   2*count f.k 3-234963:=by
 have split (i:I):
   2*(f.k i:ℤ)-1=3-(if f.k i=0 then 4 else 0)-
    (if f.k i=1 then 2 else 0)+(if f.k i=3 then 2 else 0):=by
  have hi:=cap i
  interval_cases f.k i<;>decide
 have forced:=bNF.upI d
 have one (k:ℕ):(Az.filter (fun i=>f.k i=k)).card<=count f.k k:=
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
 have third:Az.filter (fun i=>f.k i=3)=three f:=by
  ext i
  simp only[Finset.mem_filter,three,Finset.mem_univ,true_and]
  exact⟨And.right,fun hi=>⟨forced (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩),hi⟩⟩
 have charge:=uld.uz9 d cap
 rw[charge]
 simp_rw[split]
 rw[Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_sub_distrib]
 simp only[Finset.sum_ite,Finset.sum_const_zero,add_zero,Finset.sum_const,nsmul_eq_mul,
  third,show (three f).card=count f.k 3 from rfl]
 have manyZ:(1476421:ℤ)<=Az.card:=by exact_mod_cast many
 have h0:((Az.filter (fun i=>f.k i=0)).card:ℤ)<=count f.k 0:=by exact_mod_cast one 0
 have h1:((Az.filter (fun i=>f.k i=1)).card:ℤ)<=count f.k 1:=by exact_mod_cast one 1
 linarith only[manyZ,h0,h1]
open ubQ.ajb
private theorem ntq{k l:ℕ}{a H r τ y t p i m:ℤ}
  (s:Site k l a H r τ y t p i m):
  (if k=2/\1<=a then (1:ℤ) else 0)<=
     8*a+20*r-8*τ+y+(if k=0 then 12 else 0)+(if k=1 then 7 else 0)-(if k=3 then 16 else 0):=by
 have cap:=s.kind
 interval_cases k
 ·have y0:=s.node (by decide)
  simp only[show ¬(0:ℕ)=2 by decide,false_and,if_false,if_true,show ¬(0:ℕ)=1 by decide,
    show ¬(0:ℕ)=3 by decide,add_zero,sub_zero]
  have h:=(s.z rfl).1
  split_ifs at y0<;>omega
 ·have hy:=s.node (by decide)
  obtain⟨hd,_,h,_,_⟩:=s.o rfl
  norm_num
  by_cases eq:8*a+20*r-8*τ= -8
  ·have ty:0<τ:=(h eq).1
   rw[if_pos ty] at hy
   omega
  ·split_ifs at hy<;>omega
 ·have hy:=s.node (by decide)
  obtain⟨hd,h,_,_,_,_⟩:=s.d rfl
  norm_num
  by_cases ha:1<=a
  ·rw[if_pos ha]
   rcases h with ⟨hz,he⟩ | ⟨hp,he⟩
   ·rw[if_neg (by omega)] at hy
    omega
   ·rw[if_pos hp] at hy
    omega
  ·rw[if_neg ha]
   split_ifs at hy<;>omega
 ·have hy:=s.node (by decide)
  have hd:=(s.tri rfl).1
  norm_num
  split_ifs at hy<;>omega
 ·have h:=s.out rfl
  norm_num
  omega
private theorem nt5{k l:ℕ}{a H r τ y t p i m:ℤ}
  (s:Site k l a H r τ y t p i m):
  (if k=2/\1<=a then (2:ℤ) else 0)<=
     2*(8*a+20*r-8*τ)+2*y+H-a+(if k=0 then 26 else 0)+(if k=1 then 16 else 0)-
       (if k=3 then 31 else 0):=by
 have cap:=s.kind
 interval_cases k
 ·have hy:=s.node (by decide)
  have mid:=s.low (by decide)
  obtain⟨hd,h⟩:=s.z rfl
  norm_num
  rcases h with ⟨hz,hs⟩ | ⟨hp,hs|hs⟩
  ·rw[if_neg (by omega)] at hy
   omega
  ·rw[if_pos hp] at hy
   omega
  ·rw[if_pos hp] at hy
   omega
 ·have hy:=s.node (by decide)
  have mid:=s.low (by decide)
  obtain⟨hd,h,zero,_,_⟩:=s.o rfl
  norm_num
  by_cases eq:8*a+20*r-8*τ= -8
  ·obtain⟨hp,hh⟩:=zero eq
   rw[if_pos hp] at hy
   omega
  ·have above:-4<=8*a+20*r-8*τ:=by omega
   rcases h with ⟨hz,hs⟩ | ⟨hp,hs|hs⟩
   ·rw[if_neg (by omega)] at hy
    omega
   ·rw[if_pos hp] at hy
    omega
   ·rw[if_pos hp] at hy
    omega
 ·have hy:=s.node (by decide)
  have mid:=s.mid (by decide)
  obtain⟨hd,h,_,_,_,_⟩:=s.d rfl
  norm_num
  by_cases ha:1<=a
  ·rw[if_pos ha]
   rcases h with ⟨hz,hs⟩ | ⟨hp,hs|hs⟩
   ·rw[if_neg (by omega)] at hy
    omega
   ·rw[if_pos hp] at hy
    omega
   ·rw[if_pos hp] at hy
    omega
  ·rw[if_neg ha]
   split_ifs at hy<;>omega
 ·have hy:=s.node (by decide)
  have mid:=s.mid (by decide)
  obtain⟨hd,ha,_⟩:=s.tri rfl
  norm_num
  split_ifs at hy<;>omega
 ·have mid:=s.mid (by decide)
  obtain⟨⟨yl,yh⟩,_,hd,_,hs,_,_,_,_⟩:=s.out rfl
  norm_num
  rcases hs with hs|hs
  ·by_cases zero:8*a+20*r-8*τ=0
   ·by_cases hp:0<τ
    ·have hy:=(s.out rfl).2.1 hp
     omega
    ·have ht:=s.ht
     omega
   ·omega
  ·omega
def ghR(W n0 n1 v den E:ℤ):Prop:=
 2097176+E+16*v<=8*W+12*n0+7*n1 /\
 4194354+4*E+31*v<=17*W+26*n0+16*n1+den
theorem ioX{W A R H Y₀ S U C B n0 n1 v den E i m h:ℤ}{l j:ℕ}
  (aoM:Pl W A R H Y₀ S U C B)(GA:2*E<=A+den)
  (invoice:∀ (p:KP)(r:tK),hUP p r h l j->
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m):
  ghR W n0 n1 v den E:=by
 have h₀:=invoice ⟨1,0,0,1,0,0,0⟩ ⟨12,7,16,0,0,1,0⟩ (by
  intro k a H r τ y t φ i m s _ _ _ _
  have hs:=ntq s
  simp [tK.Qi,tK.node,KP.eval]
  linarith only[hs])
 have h₁:=invoice ⟨2,1,-1,2,0,0,0⟩ ⟨26,16,31,0,0,2,0⟩ (by
  intro k a H r τ y t φ i m s _ _ _ _
  have hs:=nt5 s
  simp [tK.Qi,tK.node,KP.eval]
  linarith only[hs])
 obtain⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=aoM
 simp [tK.total,KP.eval] at h₀ h₁
 exact⟨by linarith only[h₀,hu,hy],by linarith only[h₁,hu,hy,hm,GA]⟩
theorem ibv{D:kA}{S:pX D}{p q r:Fld[X]}
  {data:alJ S p q r}(G:aJM D p q r)
  (cap:∀ i,D.k i<=3):
  4*(data.e.natDegree:ℤ)<=aEP D+D.n0+D.n1:=by
 let w:tK:=⟨1,1,0,0,0,0,0⟩
 let nodes:Finset L:=(Finset.univ:Finset BinaryIRSProfile.Index).map uh4
 let ext:=uoo data \ nodes
 have sub:nodes⊆uoo data:=by
  intro x hx
  simp only[uoo,Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hx))))
 have union:nodes∪ext=uoo data:=Finset.union_sdiff_of_subset sub
 have ckf:Disjoint nodes ext:=Finset.disjoint_sdiff
 have row (x:L):=
  hWa data G.middle G.qNonzero G.pSquare G.qSquare G.rSquare
    (fun i=>(cap i).trans (by decide)) x
 have node (i:BinaryIRSProfile.Index):
    4*agn data (uh4 i)<=((q.map jK).rootMultiplicity (uh4 i):ℤ)+w.node (D.k i):=by
  rcases row (uh4 i) with ⟨j,e,m,_,a,_⟩ | ⟨out,m,a,_⟩
  ·have ij:j=i:=uh4.injective e
   subst j
   have hw:=a.wronskian_order
   have hH:=a.middle_lower
   have ha:=a.leading_nonnegative
   have hy:=a.source_order
   have hk:=cap i
   have hz (h:2<=D.k i):=a.middle_high h
   change 4*((data.d.map jK).rootMultiplicity (uh4 i):ℤ)<=_
   interval_cases hk':D.k i<;>
    simp [w,tK.node,hk']<;>(try have hhh:=hz (by omega))<;>
    split_ifs at hy<;>omega
  ·exact(out i rfl).elim
 have off (x:L)(hx:x∈ext):
    4*agn data x<=((q.map jK).rootMultiplicity x:ℤ):=by
  rcases row x with ⟨j,e,m,_,a,_⟩ | ⟨out,m,a,_⟩
  ·exact((Finset.mem_sdiff.mp hx).2 (Finset.mem_map.mpr ⟨j,Finset.mem_univ _,e⟩)).elim
  ·have ha:=a.leading_nonnegative
   have hH:=a.middle_nonnegative
   have ht:=a.numerator_nonnegative
   have hwr:=a.wronskian_order
   have hy:=a.source_unit_at_denominator_root
   change 4*((data.d.map jK).rootMultiplicity x:ℤ)<=_
   by_cases hp:(0:ℤ)<((data.d.map jK).rootMultiplicity x:ℤ)
   ·have hy:=hy hp
    linarith only[ha,hH,hwr,hy]
   ·have hq:0<=((q.map jK).rootMultiplicity x:ℤ):=Int.natCast_nonneg _
    omega
 have hn:=Finset.sum_le_sum (s:=(Finset.univ:Finset BinaryIRSProfile.Index)) (fun i _=>node i)
 have he:=Finset.sum_le_sum (s:=ext) (fun x hx=>off x hx)
 rw[Finset.sum_add_distrib,cuP D cap] at hn
 dsimp [w] at hn
 have full:=add_le_add hn he
 rw[<-Finset.sum_map (f:=fun x=>4*agn data x) (e:=uh4),
  <-Finset.sum_map (f:=fun x=>((q.map jK).rootMultiplicity x:ℤ)) (e:=uh4)] at full
 change (∑ x∈nodes,4*agn data x)+(∑ x∈ext,4*agn data x)<=
  ((∑ x∈nodes,(((q.map jK).rootMultiplicity x):ℤ))+(1*(D.n0:ℤ)+1*(D.n1:ℤ)-0*(D.n3:ℤ)))+
    ∑ x∈ext,(((q.map jK).rootMultiplicity x):ℤ) at full
 rw[add_right_comm,<-Finset.sum_union ckf,<-Finset.sum_union ckf,union,<-Finset.mul_sum,(b90 data).2.2.1] at full
 have hq:=natDegree_derivative_le (D.gj 2*D.gj 1)
 rw[<-G.qSquare,natDegree_pow] at hq
 have deg2:=D.uh3 2
 have deg1:=D.uh3 1
 have wf:=D.hWF_lo
 norm_num [wY] at deg1 deg2 wf
 have qcap:(q.natDegree:ℤ)<=1048576+aEP D:=by
  unfold aEP
  have hq':=(hq.trans (Nat.sub_le _ _)).trans natDegree_mul_le
  omega
 have mulsum:=uj9 (q.map jK) (uoo data)
 rw[natDegree_map_eq_of_injective (jK).injective] at mulsum
 have deg:(∑ x∈uoo data,(((q.map jK).rootMultiplicity x):ℤ))<=q.natDegree:=by exact_mod_cast mulsum
 linarith only[full,qcap,deg]
theorem ii7{W A R H Y₀ S U C B n0 n1 v den E i m:ℤ}
 (b:Pl W A R H Y₀ S U C B)(uc:4*U<=W+n0+n1)
 (paid:(⟨6291243,3014490,3936928,1003588,56791,279000,224671⟩:tK).total
  ((⟨315536,1475712,0,-191351,-1477322,2766709,0⟩:KP).eval
   (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m):
  ado ⟨6291243,3014490,3936928,1003588,56791,279000,224671⟩
   4001610 1000 W n0 n1 v den E i m:=by
 obtain⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold ado
 simp only[tK.total,KP.eval] at paid
 norm_num
 rcases ha with ha|ha<;>linarith only[hm,hu,hy,he,hc,hn,hb,ha,paid,uc]
theorem ibC{W A R H Y₀ S U C B n0 n1 v den E i m:ℤ}
 (b:Pl W A R H Y₀ S U C B)(uc:4*U<=W+n0+n1)
 (paid:(⟨6291243,3014490,3936928,979588,56791,271000,224671⟩:tK).total
  ((⟨315536,1475712,0,-193351,-1493322,2782709,0⟩:KP).eval
   (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m):
  ado ⟨6291243,3014490,3936928,979588,56791,271000,224671⟩
   4017610 1000 W n0 n1 v den E i m:=by
 obtain⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold ado
 simp only[tK.total,KP.eval] at paid
 norm_num
 rcases ha with ha|ha<;>linarith only[hm,hu,hy,he,hc,hn,hb,ha,paid,uc]
def inI(p:KP)(r:tK)(h:ℤ)(l j:ℕ):Prop:=
 ∀ {k:ℕ}{a H ρ τ y t φ i m:ℤ},Site k l a H ρ τ y t φ i m->h∣τ ->
 aAa a H ρ τ->aa8 j a ρ τ y t φ->aSQ k a H ρ τ y ->
 r.den*(a%2)+r.Qi k a<=
 p.eval (8*a+20*ρ-8*τ) H a y τ (Ce h τ) φ+r.node k+(r.i*i+r.m*m)
def ifH(h:ℤ)(l j:ℕ)(W n0 n1 v den E i m:ℤ):Prop:=
 ∃ A R H Y₀ S U C B:ℤ,Pl W A R H Y₀ S U C B/\4*U<=W+n0+n1/\S<=2097152+8*U /\
  ∀ (p:KP)(r:tK),inI p r h l j->
   r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m
theorem fEu(F:aqF data)(D₁:Lab data g)
 (c:g^4=jF.coeff 1)(G:aJM D p q r){J J₄:Finset I}
 (M:bBa F J J₄)(p0:S.P0=0)(m21:S.M21≠0):
 ifH F.order (level F D₁) D₁.j (aEP D) D.n0 D.n1 D.n3
   (denominator (D.gj 2)).natDegree (ujU D).card J.card J₄.card:=by
 obtain⟨hsa,hsr,hsτ,hsy,hso⟩:=b90 data
 let s:=uoo data
 have he:8*(data.e.natDegree:ℤ)<=(data.source.natDegree:ℤ):=by
  have:=data.degree_source
  clear*-this;omega
 refine⟨(D.gj 2).natDegree,jO data.R,∑ x∈s,aOT D x,∑ x∈s,amX data x,
  data.source.natDegree,data.e.natDegree,∑ x∈s,Ce F.order (agn data x),∑ x∈s,aA0 F D₁ x,
  ⟨uAiR data G M.cap,(dr9 data G p0 m21).1,hsy,he,jdH F s,
   Int.natCast_nonneg _,cVm F D₁ c G.qNonzero,dr8 data G⟩,ibv (data:=data) G M.cap,?_,?_⟩
 ·have hs:=natDegree_add_le (jF*data.e^8) (data.d^8)
  rw[<-data.source_form,natDegree_mul (show jF≠0 from fun eq=>by
   have hh:=UZ
   rw[eq,natDegree_zero] at hh
   omega) (pow_ne_zero _ data.e_ne),natDegree_pow,natDegree_pow,UZ,data.degree_d] at hs
  omega
 ·intro b w test
  let cost (x:L):ℤ:=b.eval (8*ajn D x+20*axB data x-8*agn data x)
    (aOT D x) (ajn D x) (amX data x) (agn data x)
    (Ce F.order (agn data x)) (aA0 F D₁ x)
  let nodes:Finset L:=(Finset.univ:Finset I).map uh4
  let ext:Finset L:=s \ nodes
  have hnodes_sub:nodes⊆s:=by
   intro x hx
   simp only[s,uoo,Finset.mem_union]
   exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hx))))
  have hs_union:nodes∪ext=s:=Finset.union_sdiff_of_subset hnodes_sub
  have hdisj:Disjoint nodes ext:=Finset.disjoint_sdiff
  have hnode (i:I):
    w.den*(ajn D (uh4 i)%2)+w.Qi (D.k i) (ajn D (uh4 i))<=
    cost (uh4 i)+w.node (D.k i)+(w.i*HO J i+w.m*HO J₄ i):=
   test (aGj F D₁ c G M i) (F.u45 _) (by
    obtain⟨_,_,_,_,_,_,_,h⟩:=cpD data i ((M.cap i).trans (by decide))
      G.middle G.qNonzero G.pSquare G.qSquare G.rSquare
    rw[b93,cNk,b9T,caa D G.middle]
    exact h) (cVg F D₁ c G.qNonzero _ (by
     intro ht
     have site:=aGj F D₁ c G M i
     unfold sample at site
     have hy:=site.node (M.cap i)
     rw[cTT,(dsn i).2,Nat.cast_one]
     exact(hy.trans (if_pos ht)).symm)) (itC G M.cap i)
  have hext (x:L)(hx:x∈ext):w.den*(ajn D x%2)<=cost x:=by
   have hout:aG5 x:=fun i hi=>
    (Finset.mem_sdiff.mp hx).2 (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,hi⟩)
   obtain⟨_,_,_,_,raw72⟩:=dsv data G.middle G.qNonzero
    G.pSquare G.qSquare G.rSquare x hout
   have OY:aAa (ajn D x) (aOT D x) (axB data x) (agn data x):=by
    rw[cNg D G.middle x hout]
    exact raw72
   have site:=outside F D₁ c G x hout
   have h:=test site (F.u45 x) OY (cVg F D₁ c G.qNonzero x (by
    intro ht
    rw[po,Polynomial.rootMultiplicity_eq_zero (u0m x hout),Nat.cast_zero]
    unfold sample at site
    exact((site.out rfl).2.1 ht).symm)) (iqr G x hout)
   simpa [tK.Qi,tK.node,cost] using h
  have hn:=Finset.sum_le_sum (s:=(Finset.univ:Finset I)) (fun i _=>hnode i)
  have hx:=Finset.sum_le_sum (s:=ext) hext
  have hp:(∑ i:I,(w.i*HO J i+w.m*HO J₄ i))=w.i*J.card+w.m*J₄.card:=by
   rw[Finset.sum_add_distrib,<-Finset.mul_sum,<-Finset.mul_sum,bdj,bdj]
  have all:
     (∑ x∈s,w.den*(ajn D x%2))+w.e*(ujU D).card<=
     (∑ x∈s,cost x)+(w.z*D.n0+w.o*D.n1-w.v*D.n3)+(w.i*J.card+w.m*J₄.card):=by
   rw[<-hs_union,Finset.sum_union hdisj,Finset.sum_union hdisj,Finset.sum_map,Finset.sum_map]
   rw[Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
    hp,cvW,cuP D M.cap] at hn
   linarith only[hn,hx]
  unfold s at all
  rw[<-Finset.mul_sum,hso] at all
  simp only[cost,KP.eval,Finset.sum_add_distrib,Finset.sum_sub_distrib,<-Finset.mul_sum] at all
  rw[hsa,hsr,hsτ] at all
  exact all
structure fIM (W n0 n1 v den E i m:ℤ):Prop where
 bpfour1:ado bsD 3999992 0 W n0 n1 v den E i m
 bpfour2:ado bmy 3999995 0 W n0 n1 v den E i m
 bpfour3:ado bsE 3999993 0 W n0 n1 v den E i m
 bpfour4:ado bsF 3999990 0 W n0 n1 v den E i m
 bpfour5:ado bzg 4200000 0 W n0 n1 v den E i m
theorem isd(F:aqF data)(D₁:Lab data g)
 (c:g^4=jF.coeff 1)(G:aJM D p q r){J J₄:Finset I}
 (M:bBa F J J₄)(p0:S.P0=0)(m21:S.M21≠0)
 (h:(F.order:ℤ)=4)(jl:3<=level F D₁ /\ level F D₁<=4):
 fIM (aEP D) D.n0 D.n1 D.n3 (denominator (D.gj 2)).natDegree (ujU D).card J.card J₄.card:=by
 obtain⟨A,R,H,Y₀,S₀,U,C,B,bnd,uc,sc,invoice⟩:=fEu F D₁ c G M p0 m21
 refine⟨iK4 bnd uc sc ?_,
  iK5 bnd uc sc ?_,
  iK6 bnd uc sc ?_,
  iK7 bnd uc sc ?_,
  iLn bnd uc sc ?_⟩
 ·exact invoice _ _ (fun s dv _ _ _=>iKU h jl s dv)
 ·exact invoice _ _ (fun s dv _ _ _=>iKV h jl s dv)
 ·exact invoice _ _ (fun s dv _ _ _=>iKW h jl s dv)
 ·exact invoice _ _ (fun s dv _ _ _=>iKX h jl s dv)
 ·exact invoice _ _ (fun s dv _ _ _=>iLl h jl s dv)
end
end ProximityPrize.SubmissionBinaryLower.ufn.Nq
end UnitBetaResult60
end ProofsBetaClose62
