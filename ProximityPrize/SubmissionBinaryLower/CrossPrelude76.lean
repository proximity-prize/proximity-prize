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
namespace ProximityPrize.SubmissionBinaryLower.uAYb
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY Ndom)
open ubi ubw ucq ucZ
open ucK uck ucz udC ueF ueS
open ucb udR ucF uby
open uda ubY udo
open udH (udb feeRows diagonalTop)
open ucF (cut)
open udj (regular three)
open ueK (exceptional)
open ucg (count ueQ)
open ubx (A linePow)
open udD (G_val)
open ucu (exceptionalCount nativeExceptional)
open ucV (evalXAt lineOrd)
open ucT.Weighted (ubm)
open scoped Classical BigOperators
set_option maxHeartbeats 4900000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
section
private theorem uDcA:affineMoments 1048575 2146 14029 2147 = ![2305878,3298942792,0,3459187288650004,5568426737904343939,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private theorem uDbl:affineMoments 1048575 2146 14029 14029 = ![27810591,209568312150,0,219748063903032498,2069447533375923412246,0,0,0]:=by
 apply udB 1048575 2146 14029 2147 5941 0 2146 0 2147 0 0 (by decide) _ _ uDcA
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem uDbm:affineMoments 1048575 2146 14029 14030 = ![27812737,209598418384,0,219779632545047463,2069890409854751356231,0,0,0]:=by
 rw[show (14030:ℕ)=14029+1 by decide,momentsNext,uDbl]
 decide+kernel
theorem ufc:affineMoments 1048575 2146 14029 16176 = ![30115395,243550726460,1648318994,255381170691502760,2595446904371131366525,26102515859758648681,24893325239036,1769058072210]:=by
 apply udB 1048575 2146 14029 14030 1073 1 2146 2 2144 2 (-2) (by decide) _ _ uDbm
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem uBev:affineMoments 1048575 2145 14025 2146 = ![2303731,3294335330,0,3454356021487085,5558058838572719765,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private theorem uBeU:affineMoments 1048575 2145 14025 14026 = ![27792271,209381928470,0,219552626668174085,2067158076047222094365,0,0,0]:=by
 apply udB 1048575 2145 14025 2146 5940 0 2145 0 2146 0 0 (by decide) _ _ uBev
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem uBeb:affineMoments 1048575 2145 14025 16170 = ![30092783,243292625606,1646016336,255110532627823125,2591915991596660484085,26058284465360603720,24851142849280,1765763736880]:=by
 apply udB 1048575 2145 14025 14026 1072 1 2144 2 2144 2 (-2) (by decide) _ _ uBeU
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
theorem ufa:affineMoments 1048575 2145 14025 16171 = ![30092783,243292625606,1646016336,255110532627823125,2591915991596660484085,26058284465360603720,24851142849280,1765763736880]:=by
 rw[show (16171:ℕ)=16170+1 by decide,momentsNext,uBeb]
 decide+kernel
private def _cfg:UgZCore.Cfg :=
 ⟨4777,2146,915,1158,386,14029,22613,24264701149,413271808,453419766,453509898,5936200000000000000,true,103041696235,2,
  ⟨true,1273,10784254635,144,104,427822,13087502766,23869660249,0,0⟩,⟨true,1273,10784254635,144,104,427822,13087502766,41196663972,0,0⟩,
  30115395,243550726460,1648318994,255381170691502760,2595446904371131366525,26102515859758648681,24893325239036,1769058072210,
  30092783,243292625606,1646016336,255110532627823125,2591915991596660484085,26058284465360603720,24851142849280,1765763736880,
  39635046807,156886968770163,39620172158,156812640425537,39601975636,156714739164920,46982412250,197840244527297,46924827326,197518154005185,58090710267,264792898353768,58023977875,264390344422080,63596062620,300055360580565,63501783758,299461113281272⟩
abbrev affineWeight:=_cfg.affineWeight
abbrev rawMargin:=_cfg.rawMargin
abbrev udx:=_cfg.udx
private theorem _cert:UgZCore.Cert _cfg :=
 ⟨ufc,ufa,(by decide+kernel),(by decide+kernel),(.inr (by decide+kernel)),by decide+kernel,(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel))⟩
private theorem _aw:_cfg.checkAW 16960700625 2146 16955457750 2145 17944278713 (-1830) 486 (-1058)=true:=by decide+kernel
private theorem _rm10:_cfg.checkRM 1 5 0 (-4037420736515859201684) 13644419213152040 32998390334895448 16497260788481154 (-15262619926447020) 409694876774064 (-1044036701532610)=true:=by decide+kernel
private theorem _rm11:_cfg.checkRM 1 42 0 (-4037629388026729137618) 13644418099719069 32998543748277536 16497415548405870 (-15261655041562496) 408894980263494 (-1044097604137042)=true:=by decide+kernel
private theorem _rm12:_cfg.checkRM 1 42 37 (-4037840953921003494241) 13644357197114637 32998699661250716 16497571461379050 (-15261696447958652) 408985120113562 (-1043975713729832)=true:=by decide+kernel
private theorem _rm20:_cfg.checkRM 2 10 0 (-8074841464127966554132) 27288838396211297 65996780597013390 32994521540577846 (-30525239819232512) 819389752644116 (-2088073400762562)=true:=by decide+kernel
private theorem _rm21:_cfg.checkRM 2 84 0 (-8075258767149706426000) 27288836169345355 65997087423777566 32994831060427278 (-30523310049463464) 817789959622976 (-2088195205971426)=true:=by decide+kernel
private theorem _rm22:_cfg.checkRM 2 84 74 (-8075681898938255139246) 27288714364136491 65997399249723926 32995142886373638 (-30523392862255776) 817970239323112 (-2087951425157006)=true:=by decide+kernel
theorem cross_pass(q:ℕ)(hq:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0<=n₀)(hn1:0<=n₁)(hv:0<=n₃)(he:0<=E)(hz:0<=tau)
  (plane:t+2*(n₀+n₁)<=535572)(ec:E+3*n₃<=296264)
  (tight42:1000*t+1317*(n₀+n₁)<=324074000+1145*n₃)(upper:t<=432678)(ht:tau<=t)
  (saved:1000000*t+2434298*n₀+1217079*n₁-1122903*n₃-74742*tau+31034*E<296892*1000000)
  (row:295961*1000000<=1000000*t+2418879*n₀+1209322*n₁-1118652*n₃-76475*tau+30003*E):
  udx q t n₀ n₁ n₃ E tau:=by
 refine⟨?_,?_,?_,?_,?_⟩
 ·apply UgZCore.aw1_of_check _aw;linarith only[row,hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane,saved]
 ·apply UgZCore.aw2_of_check _aw;linarith only[row,hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane,saved]
 · rcases hq with rfl | rfl
   ·rw [UgZCore.rawMargin_of_check _rm10];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
   ·rw [UgZCore.rawMargin_of_check _rm20];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
 · rcases hq with rfl | rfl
   ·rw [UgZCore.rawMargin_of_check _rm11];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
   ·rw [UgZCore.rawMargin_of_check _rm21];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
 · rcases hq with rfl | rfl
   ·rw [UgZCore.rawMargin_of_check _rm12];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
   ·rw [UgZCore.rawMargin_of_check _rm22];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
theorem ugZ{u₀ u₁:I->K}{q:ℕ}(hq:q=1\/q=2)
 (f:Model u₀ u₁ q)(window:ResidualWindow f)
 (kcap: ∀ i,f.k i<=3)(hi:f.WF<=5675552)(n3:(three f).card<=98755)
 (d:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) d)
 (S:Finset K)(P:K->K[X])(Az:K->Finset I)
 (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
 (gap: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
 (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
 FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):=UgZAFuCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
end
end ProximityPrize.SubmissionBinaryLower.uAYb
end ProofsCrossExtra65
section ProofsBetaClose62
section UnitBetaJoint62
namespace ProximityPrize.SubmissionBinaryLower.ufn.J60
open Polynomial ubl ubY ubY.ubN u1R
open ubQ ucB ucP udk
open BetaKernel.NativeTypes ucw ucG ujy
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxRecDepth 6500
set_option maxHeartbeats 2400000
local notation "Fld" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure Fld
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => algebraMap Fld L
attribute [local irreducible] Ndom
variable {D:ubN}{S:ubh D}{p q r:Fld[X]}
variable {data:NativeFlatBetaData S p q r}
private theorem nLinear:Ndom=linear (algebraMap BF64 Fld) row21:=by
 have t:=tower_eq (φ:=C) 21 le_rfl (Polynomial.X:Fld[X])
 rw[tower_row,upX] at t
 simpa only [linear,eval₂_C_X] using t.symm
private theorem nCoeff(j:ℕ)(b:j<=20):Ndom.coeff (2^j)≠0:=by
 rw[nLinear,uek]
 apply(_root_.map_ne_zero (algebraMap BF64 Fld)).mpr
 interval_cases j<;>decide+kernel
private theorem frobSupport(p:Fld[X])(j n:ℕ)(nd:¬ 2^j∣n) :
 (p^(2^j)).coeff n=0:=by
 rw[<-map_iterateFrobenius_expand 2 p j,coeff_map,coeff_expand (by positivity),if_neg nd,map_zero]
private theorem resPower(j i:ℕ)(h:2^i%(2^(j+3):ℕ)=2^(j+2)):2^i=(2:ℕ)^(j+2):=by
 by_cases hi:(j+3<=i)
 ·have hd:(2:ℕ)^(j+3)∣2^i:=pow_dvd_pow _ hi
  rw[Nat.mod_eq_zero_of_dvd hd] at h
  exact False.elim ((ne_of_gt (by positivity:0 < (2:ℕ)^(j+2))) h.symm)
 have lt:(2:ℕ)^i<2^(j+3):=Nat.pow_lt_pow_right (by decide) (by omega)
 simpa only [Nat.mod_eq_of_lt lt] using h
theorem source_residue_bound{D:ubN}{S:ubh D}{p q r:Fld[X]}
  {data:NativeFlatBetaData S p q r}(F:NativeRootLevel data) :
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
 obtain⟨N,hN⟩:∃ N,N=Ndom:=⟨_,rfl⟩
 have eq:data.source=N*F.e0^k+F.d0^k:=by
  rw[hN,data.source_form,F.denominator,F.numerator,<-pow_mul,<-pow_mul]
  change _=Ndom*F.e0^k+F.d0^k
  rw[root]
 have nZ:(F.d0^k).coeff (b+m)=0:=by
  apply frobSupport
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
  exact nCoeff (j+2) j20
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
      exact h₂ (frobSupport _ _ _ nd)
    have eqx:x.1+x.2=b+m:=Finset.mem_antidiagonal.mp hx
    have modx:x.1%k=b:=by
      have q:=congrArg (fun z:ℕ=>z%k) eqx
      rw[total] at q
      simpa only [Nat.add_mod,Nat.mod_eq_zero_of_dvd dv,add_zero,Nat.mod_mod] using q
    rw[hN,nLinear] at h₁
    obtain⟨i,hi⟩:=usv _ _ _ h₁
    have ev:x.1=b:=by rw[hi];exact resPower j i (hi ▸ modx)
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
abbrev frame80(S:Source F)(η:BF64 →+* F)(p:F[X]):=
 Frame S 2048 1024 (linear η high9) (linear η low9) p
theorem make80(η:BF64 →+* F)(u v M:F[X])
  (un:u≠0)(vn:v≠0)(red:IsCoprime u v)
  (sm:u.natDegree=v.natDegree+1024)
  (eq:M=linear η low9+(linear η high9)^(2^11)):
  ∃ (S:Source F)(p:F[X]),frame80 S η p/\S.J=u/\S.e=v /\
   S.U=M*v^(2^11)+u^(2^11):=by
 let Lp:=linear η low9
 let Hp:=linear η high9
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
 have dt:Lp.natDegree=1024:=udv η low9 10 u4E.1 u4E.2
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
 have cop:IsCoprime U (v^(2^11)):=by
  have r:IsCoprime (u^(2^11)) (v^(2^11)):=red.pow
  obtain⟨a,b,t⟩:=r
  refine⟨a,b-a*M,?_⟩
  unfold U
  linear_combination t
 exact⟨S,p,⟨rfl,⟨11,rfl⟩,un,vn,nz,red,cop,add_linear _ _,add_linear _ _,ej,eu,sm,top⟩,
  rfl,rfl,rfl⟩
end
theorem mapN80:Ndom.map (algebraMap Fld L) =
  linear ((algebraMap Fld L).comp (algebraMap BF64 Fld)) low9+(linear ((algebraMap Fld L).comp (algebraMap BF64 Fld)) high9)^(2^11):=by
 have map (xs:List BF64):(linear (algebraMap BF64 Fld) xs).map (algebraMap Fld L) =
   linear ((algebraMap Fld L).comp (algebraMap BF64 Fld)) xs:=by
  have e:(mapRingHom (algebraMap Fld L)).comp (C.comp (algebraMap BF64 Fld)) =
   C.comp ((algebraMap Fld L).comp (algebraMap BF64 Fld)):=by ext;simp
  unfold linear
  have h:=leval_map (C.comp (algebraMap BF64 Fld)) (mapRingHom (algebraMap Fld L)) xs (Polynomial.X:Fld[X])
  rw[e] at h
  simpa using h
 rw[split9,Polynomial.map_add,Polynomial.map_pow,map,map]
theorem sourceHalf80(F:NativeRootLevel data)(five:8<=F.j) :
    2*(∑ i:I,sourceOrder data (uh4 i))<=(data.source.natDegree:ℤ):=by
 let n:=2^(F.j-8)
 obtain⟨dr,er,hd,he0,cr,dr0,er0⟩ :
    ∃ dr er:Fld[X],F.d0^n=dr/\F.e0^n=er/\IsCoprime dr er/\dr≠0/\er≠0 :=
  ⟨_,_,rfl,rfl,F.reduced.pow,pow_ne_zero n F.d_nonzero,pow_ne_zero n F.e_nonzero⟩
 have hh:2^F.j=n*2^8:=by
  dsimp only[n]
  rw[<-pow_add,Nat.sub_add_cancel five]
 have dd:data.d=dr^(2^8):=by rw[F.numerator,hh,pow_mul,hd]
 have ee:data.e=er^(2^8):=by rw[F.denominator,hh,pow_mul,he0]
 let u:=dr.map jK
 let v:=er.map jK
 have un:u≠0:=(Polynomial.map_ne_zero_iff (jK).injective).mpr dr0
 have vn:v≠0:=(Polynomial.map_ne_zero_iff (jK).injective).mpr er0
 have cop:IsCoprime u v:=cr.map (Polynomial.mapRingHom jK)
 have sz:u.natDegree=v.natDegree+1024:=by
  have hh:=data.degree_d
  rw[dd,ee,natDegree_pow,natDegree_pow] at hh
  unfold u v
  rw[natDegree_map,natDegree_map]
  change 256*dr.natDegree=262144+256*er.natDegree at hh
  omega
 obtain⟨P,b,f,ju,ev,src⟩:=make80 _ u v (Ndom.map jK) un vn cop sz mapN80
 have he:P.U=data.source.map jK:=by
  rw[src,data.source_form,ee,dd,Polynomial.map_add,Polynomial.map_mul,
   Polynomial.map_pow,Polynomial.map_pow,Polynomial.map_pow,Polynomial.map_pow,<-pow_mul,<-pow_mul]
  rfl
 let A:Finset I:=Finset.univ.filter fun i=>0<sourceOrder data (uh4 i)
 let R:=A.map uh4
 have joint:Joint P R:=by
  intro x hx
  obtain⟨i,hi,rfl⟩:=Finset.mem_map.mp hx
  have hm:=(Finset.mem_filter.mp hi).2
  unfold sourceOrder at hm
  have hn:data.source.map jK≠0:=by rw[<-he];exact f.un
  have hr:(data.source.map jK).eval (uh4 i)=0:=
   (rootMultiplicity_pos hn).mp (by exact_mod_cast hm)
  have hw:(Ndom.map jK).eval (uh4 i)=0:=by
   change (Ndom.map jK).eval (jK (BinaryIRSProfile.domain i))=0
   rw[eval_map_apply,show Ndom.eval _=0 from ujw i,map_zero]
  have z:=hr
  rw[<-he,src,eval_add,eval_mul,hw,zero_mul,zero_add,eval_pow] at z
  have j:u.eval (uh4 i)=0:=by
   by_contra nz
   exact pow_ne_zero _ nz z
  rw[ju,he,ev]
  refine⟨j,hr,?_⟩
  intro ve
  obtain⟨a,b,eq⟩:=cop
  have h:=congrArg (Polynomial.eval (uh4 i)) eq
  simp [eval_add,eval_mul,j,ve] at h
 have top:=f.top
 change P.U.natDegree=max (2048*P.e.natDegree+1024) (2048*b.natDegree) at top
 have bd:2*R.card<=P.U.natDegree:=by
  by_cases small:P.U.natDegree<=2048
  ·have v:=cut_card (ucG.rank91 _ f (by omega) (by omega)) joint
   omega
  have cap:R.card<=u.natDegree:=by
   by_contra! bad
   apply un
   exact vanish_on u R bad (fun x hx=>by rw[<-ju];exact(joint x hx).1)
  rw[ev] at top
  omega
 rw[he,natDegree_map,show R.card=A.card from Finset.card_map _] at bd
 have sub:(∑ i:I,sourceOrder data (uh4 i))<=(A.card:ℤ):=by
  have sep:(data.source.map jK).Separable:=
   (PerfectField.separable_iff_squarefree.mpr data.source_squarefree).map
  calc
   _ <= ∑ i:I,if 0<sourceOrder data (uh4 i) then (1:ℤ) else 0:=by
    apply Finset.sum_le_sum
    intro i _
    split_ifs with ht
    ·unfold sourceOrder
     exact_mod_cast rootMultiplicity_le_one_of_separable sep (uh4 i)
    exact le_of_not_gt ht
   _=_:=by rw[<- Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
 omega
theorem sourceBound78(F:NativeRootLevel data)(five:5<=F.j) :
    3*(∑ i:I,sourceOrder data (uh4 i))<=(data.source.natDegree:ℤ)+4550:=by
 let n:=2^(F.j-5)
 obtain⟨dr,er,hd,he0,cr,dr0,er0⟩ :
    ∃ dr er:Fld[X],F.d0^n=dr/\F.e0^n=er/\IsCoprime dr er/\dr≠0/\er≠0 :=
  ⟨_,_,rfl,rfl,F.reduced.pow,pow_ne_zero n F.d_nonzero,pow_ne_zero n F.e_nonzero⟩
 have hh:2^F.j=n*2^5:=by
  dsimp only[n]
  rw[<-pow_add,Nat.sub_add_cancel five]
 have dd:data.d=dr^(2^5):=by rw[F.numerator,hh,pow_mul,hd]
 have ee:data.e=er^(2^5):=by rw[F.denominator,hh,pow_mul,he0]
 let u:=dr.map jK
 let v:=er.map jK
 have un:u≠0:=(Polynomial.map_ne_zero_iff (jK).injective).mpr dr0
 have vn:v≠0:=(Polynomial.map_ne_zero_iff (jK).injective).mpr er0
 have cop:IsCoprime u v:=cr.map (Polynomial.mapRingHom jK)
 have sz:u.natDegree=v.natDegree+8192:=by
  have hh:=data.degree_d
  rw[dd,ee,natDegree_pow,natDegree_pow] at hh
  unfold u v
  rw[natDegree_map,natDegree_map]
  change 32*dr.natDegree=262144+32*er.natDegree at hh
  omega
 obtain⟨P,b,f,ju,ev,src⟩:=uA8i _ u v (Ndom.map jK) un vn cop sz ujy.uAXS
 have he:P.U=data.source.map jK:=by
  rw[src,data.source_form,ee,dd,Polynomial.map_add,Polynomial.map_mul,
   Polynomial.map_pow,Polynomial.map_pow,Polynomial.map_pow,Polynomial.map_pow,<-pow_mul,<-pow_mul]
  rfl
 let A:Finset I:=Finset.univ.filter fun i=>0<sourceOrder data (uh4 i)
 let R:=A.map uh4
 have joint:Joint P R:=by
  intro x hx
  obtain⟨i,hi,rfl⟩:=Finset.mem_map.mp hx
  have hm:=(Finset.mem_filter.mp hi).2
  unfold sourceOrder at hm
  have hn:data.source.map jK≠0:=by rw[<-he];exact f.un
  have hr:(data.source.map jK).eval (uh4 i)=0:=
   (rootMultiplicity_pos hn).mp (by exact_mod_cast hm)
  have hw:(Ndom.map jK).eval (uh4 i)=0:=by
   change (Ndom.map jK).eval (jK (BinaryIRSProfile.domain i))=0
   rw[eval_map_apply,show Ndom.eval _=0 from ujw i,map_zero]
  have z:=hr
  rw[<-he,src,eval_add,eval_mul,hw,zero_mul,zero_add,eval_pow] at z
  have j:u.eval (uh4 i)=0:=by
   by_contra nz
   exact pow_ne_zero _ nz z
  rw[ju,he,ev]
  refine⟨j,hr,?_⟩
  intro ve
  obtain⟨a,b,eq⟩:=cop
  have h:=congrArg (Polynomial.eval (uh4 i)) eq
  simp [eval_add,eval_mul,j,ve] at h
 have bd:=umz.uAeU _ f joint
 rw[he,natDegree_map,show R.card=A.card from Finset.card_map _] at bd
 have sub:(∑ i:I,sourceOrder data (uh4 i))<=(A.card:ℤ):=by
  have sep:(data.source.map jK).Separable:=
   (PerfectField.separable_iff_squarefree.mpr data.source_squarefree).map
  calc
   _ <= ∑ i:I,if 0<sourceOrder data (uh4 i) then (1:ℤ) else 0:=by
    apply Finset.sum_le_sum
    intro i _
    split_ifs with ht
    ·unfold sourceOrder
     exact_mod_cast rootMultiplicity_le_one_of_separable sep (uh4 i)
    exact le_of_not_gt ht
   _=_:=by rw[<- Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
 omega
theorem uCRS(F:NativeRootLevel data)(five:F.j=5) :
  3*(∑ i:I,sourceOrder data (uh4 i))<=(data.source.natDegree:ℤ)+4550:=by
 exact sourceBound78 F five.ge
end ProximityPrize.SubmissionBinaryLower.ufn.J60
end UnitBetaJoint62
section UnitBetaResult60
section EarlierProof
namespace ProximityPrize.SubmissionBinaryLower.ufn.J60
open ubQ ubQ.Jet60
set_option maxRecDepth 6500
set_option maxHeartbeats 3800000
theorem pay1{W A R H Y₀ S U C B n0 n1 v den E i m h:ℤ}{l:ℕ}
 (b:Bounds W A R H Y₀ S U C B)
 (invoice:∀ (p:Mix)(r:Rate),uik p r h l->
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m)
 (level:h=4)(jl:3<=l/\l<=4)(infty:3*A+8*R+S-8*U<=3*W-8):
 Rate.paid ulU 3997610 W n0 n1 v den E i m:=by
 have data:=invoice _ _ (cert0 level jl)
 obtain⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold Rate.paid;simp only[Rate.total,Mix.eval] at data
 linarith only[hm,hu,hy,he,hc,hn,hb,data,infty]
end ProximityPrize.SubmissionBinaryLower.ufn.J60
end EarlierProof
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubl ubY ucB ucP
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
attribute [local irreducible] Ndom
open ProximityPrize.SubmissionBinaryLower.ufn
open ProximityPrize.SubmissionBinaryLower.ufn.J60
open udk
namespace Jet60
variable {x:L}{A T V W J:G}{a H ρ τ y θ γ u i m:ℤ}{k l:ℕ}
set_option maxHeartbeats 1950000
end Jet60
end ProximityPrize.SubmissionBinaryLower.ubQ
namespace ProximityPrize.SubmissionBinaryLower.ufn.J60
open Polynomial ubl ubY ubY.ubN u1R
open ubQ ucB ucP udk
open ujA uby
open BetaKernel.NativeTypes ubQ.Jet60
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxRecDepth 6500
set_option maxHeartbeats 1950000
set_option linter.unusedSectionVars false
local notation "Fld" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure Fld
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => algebraMap Fld L
attribute [local irreducible] Ndom
variable {D:ubN}{S:ubh D}{p q r:Fld[X]}
variable {data:NativeFlatBetaData S p q r}{g:Fld}
section
def level(F:NativeRootLevel data)(D₁:Lab data g):ℕ:=if 2<=F.j then D₁.j else 5
noncomputable def amount (F:NativeRootLevel data)(D₁:Lab data g)(x:L):ℤ:=
 if level F D₁<=4\/D₁.j<=1 then D₁.fee x else 0
theorem ofSite{F:NativeRootLevel data}{D₁:Lab data g}{x:L}
 {k:ℕ}{a H ρ τ y t i m:ℤ}
 (B:Site k (level F D₁) a H ρ τ y t (D₁.fee x) i m):
 Site k (level F D₁) a H ρ τ y t (amount F D₁ x) i m:=by
 unfold amount
 split_ifs with hh
 ·exact B
 have h : ¬level F D₁<=4:=fun u=>hh (Or.inl u)
 exact⟨B.kind,B.ha,B.ht,B.intt,B.nn,B.mn,B.one,B.two,B.node,B.low,B.mid,B.z,B.o,B.d,
  B.tri,B.out,(fun ek=>by
   obtain⟨a1,a2,a3,a4,a5,_⟩:=B.extra ek
   exact⟨a1,a2,a3,a4,a5,fun eq=>False.elim (h (by omega))⟩),
  fun e=>False.elim (h e),B.hit,by omega,by omega,fun e=>False.elim (h e),B.ext62,by omega,B.fresh1,by omega,B.node63,by omega,fun e=>False.elim (h e),B.noFour79⟩
theorem label(F:NativeRootLevel data)(D₁:Lab data g)
 (h:level F D₁<=4):2<=F.j/\level F D₁=D₁.j:=by
 unfold level at *
 split_ifs at *<;>omega
theorem po_node(P:Fld[X])(i:I):
 po P (uh4 i)=(P.rootMultiplicity (BinaryIRSProfile.domain i):ℤ):=by
 unfold po
 rw[show uh4 i=jK (BinaryIRSProfile.domain i) from rfl,
  <-eq_rootMultiplicity_map (jK).injective]
theorem grid(F:NativeRootLevel data)(D₁:Lab data g)
 (c:g^4=Ndom.coeff 1)(qn:q≠0)(x:L)(h:level F D₁<=4):
 Floor60 (level F D₁) (zz (leadingOrder D x) (ROrder data x) (tauOrder data x) (sourceOrder data x))
 (tt (po q x) (tauOrder data x) (sourceOrder data x)) (D₁.fee x):=by
 obtain⟨hf,e⟩:=label F D₁ h
 rw[e]
 exact lower F hf c qn D₁ x
theorem feeSum(F:NativeRootLevel data)(D₁:Lab data g)
 (c:g^4=Ndom.coeff 1)(qn:q≠0):
 (∑ x∈uoo data,amount F D₁ x)<=0:=by
 by_cases h:level F D₁<=4\/D₁.j<=1
 ·simp only[amount,ite_eq_left h]
  apply D₁.sum
  intro x hx
  have miss (f:L[X])(cover:f.roots.toFinset⊆uoo data):
    f.rootMultiplicity x=0:=by
   rw[<-count_roots]
   exact Multiset.count_eq_zero.mpr (fun i=>hx (cover (Multiset.mem_toFinset.mpr i)))
  have empty:tauOrder data x=0:=by
   have no:¬0<tauOrder data x:=fun hp=>hx (by
    have u:=(uAVT data x).mpr hp
    simp only[uoo,Finset.mem_union];tauto)
   have nn:0<=tauOrder data x:=Int.natCast_nonneg _
   omega
  rcases h with h|h
  ·have f:=grid F D₁ c qn x h
   rw[empty] at f
   unfold zz tt po leadingOrder sourceOrder ROrder ord at f
   rw[miss,miss,miss,miss,miss] at f
   ·simp only[Nat.cast_zero,zero_add,sub_zero,mul_zero] at f
    exact f.miss
   all_goals intro y hy;clear*-hy;simp only[uoo,Finset.mem_union];tauto
  have f:=uAuC c qn D₁ x
  rw[empty] at f
  unfold zz tt po leadingOrder sourceOrder ROrder ord at f
  rw[miss,miss,miss,miss,miss] at f
  ·simp only[Nat.cast_zero,zero_add,sub_zero,mul_zero] at f
   rcases(by omega:D₁.j=0\/D₁.j=1) with e|e
   ·simpa using f.first e
   ·simpa using f.second e
  all_goals intro y hy;clear*-hy;simp only[uoo,Finset.mem_union];tauto
 simp[amount,h]
end
section
structure Marks (F:NativeRootLevel data)(J J₄:Finset I):Prop where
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
def mark(J:Finset I)(i:I):ℤ:=if i∈J then 1 else 0
def sample(F:NativeRootLevel data)(D₁:Lab data g)(x:L)(k:ℕ)(a b:ℤ):Prop:=
 Site k (level F D₁) (leadingOrder D x) (middleOrder D x) (ROrder data x) (tauOrder data x)
  (sourceOrder data x) (tt (po q x) (tauOrder data x) (sourceOrder data x)) (amount F D₁ x) a b
theorem atNode(F:NativeRootLevel data)(D₁:Lab data g)
 (c:g^4=Ndom.coeff 1)(G:PlaceInputs D p q r){J J₄:Finset I}
 (M:Marks F J J₄)(i:I):
 sample F D₁ (uh4 i) (D.k i) (mark J i) (mark J₄ i):=by
 obtain⟨liftY,_,_,_,row,hH3,hpole3,_⟩:=
  uAVe data i ((M.cap i).trans (by decide))
   G.middle G.qNonzero G.pSquare G.qSquare G.rSquare
 have pos (hk:D.k i=3):nodeLeading D i=1/\0<nodeROrder data i:=
  uCaW data G i hk (M.prim i)
 obtain⟨hL,h0,h3,_⟩:=uCTf row (M.cap i) pos hH3 hpole3
 have one:=data.uCRh i liftY G.middle row
 have enter (ha:1<=((D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i):ℤ))
   (hh:1<=ord (BinaryIRSProfile.domain i) (planeMap (D.gj 1)/planeMap Ndom))
   (ht:4<=(data.d.rootMultiplicity (BinaryIRSProfile.domain i):ℤ)):
   (if F.j<=2 then 16 else 32)<=q.rootMultiplicity (BinaryIRSProfile.domain i):=by
  have sy:=row.source_order
  have wr:=row.wronskian_order
  split_ifs with sm
  ·clear*-ha hh ht sy wr;split_ifs at sy<;>omega
  have div:=(uCNu F sm).trans (F.u45 (uh4 i))
  rw[uAGs] at div
  unfold nodeTau at div
  clear*-ha hh ht sy wr div;split_ifs at sy<;>omega
 have check (ht:0<tauOrder data (uh4 i)):
   po Ndom (uh4 i)=sourceOrder data (uh4 i):=by
  rw[po_node,uA96,(uAh6 i).2,Nat.cast_one]
  rw[uAGs] at ht
  exact(row.source_order.trans (ite_eq_left ht)).symm
 have R:=fun h=>ready c G.qNonzero (uh4 i) h (check h)
 have fl:=grid F D₁ c G.qNonzero (uh4 i)
 unfold sample
 apply ofSite
 simp only[uAVl,uAi3,uAGs,uA96,po_node] at R fl ⊢
 rw[uAi2 D G.middle]
 refine makeNode row (M.cap i) hL h0 h3 (fun hk=>(pos hk).1) hH3 one (node64 G i liftY row) D₁
  (fun h=>(label F D₁ h).2) R fl (by unfold mark;split_ifs<;>decide)
  (by unfold mark;split_ifs<;>decide) ?_ ?_ ?_ ?_
 ·intro hk ha hh ht
  have v:=M.hit i (Or.inl ⟨hk,by clear*-ha;omega⟩) (uAVV i G.middle hh)
   (enter (by omega) hh ht)
  simp[mark,v]
 ·intro hk ha hh ht
  have v:=M.hit i (Or.inr ⟨hk,by clear*-ha;omega⟩) (uAVV i G.middle hh)
   (enter ha hh (by omega))
  simp[mark,v]
 ·intro hk ha hh ht hu
  have v:=M.hit₄ i hk (by clear*-ha;omega) (uAVV i G.middle hh)
   (enter (by omega) hh ht) (u0 i hu)
  simp[mark,v]
 ·intro hk ha hh hu
  exact k2top i hk (M.prim i) (by clear*-ha;omega) (uAVV i G.middle hh) (u0 i hu)
theorem outside(F:NativeRootLevel data)(D₁:Lab data g)
 (c:g^4=Ndom.coeff 1)(G:PlaceInputs D p q r)(x:L)(out:Outside x):
 sample F D₁ x 4 0 0:=by
 obtain⟨liftY,_,row,hpole⟩:=
  uA9e data G.middle G.qNonzero G.pSquare G.qSquare G.rSquare x out
 have hpole':tauOrder data x=0->ROrder data x<0 ->
   BetaExteriorPoleClass (leadingOrder D x) (u2P D x) (ROrder data x) (sourceOrder data x):=by
  intro ht hr
  have ht0:(data.d.map jK).rootMultiplicity x=0:=by
   unfold tauOrder at ht;exact_mod_cast ht
  exact hpole ht0 hr
 obtain⟨hD,ho,he⟩:=uCTd row hpole'
 have check (ht:0<tauOrder data x):po Ndom x=sourceOrder data x:=by
  rw[po,Polynomial.rootMultiplicity_eq_zero (u0m x out),Nat.cast_zero]
  exact(row.source_unit_at_denominator_root ht).symm
 unfold sample
 apply ofSite
 rw[uAeI D G.middle x out]
 exact makeOutside row hpole' (uCZT G x liftY row) hD ho (fun i j k=>(he i j k).1) (uCCC G x liftY row) D₁ (fun h=>(label F D₁ h).2)
  (fun h=>ready c G.qNonzero x h (check h)) (grid F D₁ c G.qNonzero x)
end
section
theorem sum_node(D:ubN)(cap:∀ i,D.k i<=3)(w:Rate):
 (∑ i:I,w.node (D.k i))=w.z*D.n0+w.o*D.n1-w.v*D.n3:=by
 have hterm (i:I):w.node (D.k i) =
   (if D.k i=0 then w.z else 0)+(if D.k i=1 then w.o else 0)-
   (if 3<=D.k i then w.v else 0):=by
  have hi:=cap i
  simp only[Rate.node,show D.k i=3↔3<=D.k i by omega]
 have hc0:(Finset.univ.filter fun i:I=>D.k i=0).card=D.n0:=by
  unfold ubN.n0;congr 1
 have hc1:(Finset.univ.filter fun i:I=>D.k i=1).card=D.n1:=by
  unfold ubN.n1;congr 1
 have hc3:(Finset.univ.filter fun i:I=>3<=D.k i).card=D.n3:=by
  unfold ubN.n3;congr 1
 simp_rw[hterm]
 rw[Finset.sum_sub_distrib,Finset.sum_add_distrib,
  <-Finset.sum_filter,<-Finset.sum_filter,<-Finset.sum_filter,
  Finset.sum_const,Finset.sum_const,Finset.sum_const,hc0,hc1,hc3]
 simp only[nsmul_eq_mul]
 ring
theorem sum_pen(D:ubN)(w:Rate):
 (∑ i:I,w.pen (D.k i) (leadingOrder D (uh4 i)))=
  w.e*(ujU D).card:=by
 have pt (i:I):w.pen (D.k i) (leadingOrder D (uh4 i))=
   if D.k i=2/\(D.gj 2).eval (BinaryIRSProfile.domain i)=0 then w.e else 0:=by
  rw[uAVl]
  have mult:=rootMultiplicity_pos (x:=BinaryIRSProfile.domain i) D.ucc
  unfold Rate.pen nodeLeading
  simp only[Polynomial.IsRoot] at mult
  have cond:1<=((D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i):ℤ) ↔
    (D.gj 2).eval (BinaryIRSProfile.domain i)=0:=by
   refine Iff.trans ?_ mult
   clear*-mult;omega
  simp only[cond]
 simp only[pt,<-Finset.sum_filter,ujU,Finset.sum_const,nsmul_eq_mul]
 ring
theorem sum_mark(J:Finset I):(∑ i:I,mark J i)=(J.card:ℤ):=by
 simp[mark,<-Finset.sum_filter]
theorem aggregate(F:NativeRootLevel data)(D₁:Lab data g)
 (c:g^4=Ndom.coeff 1)(G:PlaceInputs D p q r){J J₄:Finset I}
 (M:Marks F J J₄)(p0:S.P0=0)(m21:S.M21≠0):
 Total F.order (level F D₁) (betaWeight D) D.n0 D.n1 D.n3
   (denominator (D.gj 2)).natDegree (ujU D).card J.card J₄.card:=by
 obtain⟨hsa,hsr,hsτ,hsy,hso⟩:=uASD data
 let s:=uoo data
 have he:8*(data.e.natDegree:ℤ)<=(data.source.natDegree:ℤ):=by
  have:=data.degree_source
  clear*-this;omega
 refine⟨(D.gj 2).natDegree,spatialDegree data.R,∑ x∈s,middleOrder D x,∑ x∈s,sourceOrder data x,
  data.source.natDegree,data.e.natDegree,∑ x∈s,max 0 (tauOrder data x-(F.order:ℤ)),∑ x∈s,amount F D₁ x,
  ⟨uAiR data G M.cap,(uAZ3 data G p0 m21).1,hsy,he,uAtE F,
   Int.natCast_nonneg _,feeSum F D₁ c G.qNonzero,uAZ0 data G⟩,?_⟩
 intro b w test
 let cost (x:L):ℤ:=b.eval (8*leadingOrder D x+20*ROrder data x-8*tauOrder data x)
   (middleOrder D x) (leadingOrder D x) (sourceOrder data x) (tauOrder data x)
   (max 0 (tauOrder data x-(F.order:ℤ))) (amount F D₁ x)
 let nodes:Finset L:=(Finset.univ:Finset I).map uh4
 let ext:Finset L:=s \ nodes
 have hnodes_sub:nodes⊆s:=by
  intro x hx
  simp only[s,uoo,Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hx))))
 have hs_union:nodes∪ext=s:=Finset.union_sdiff_of_subset hnodes_sub
 have hdisj:Disjoint nodes ext:=Finset.disjoint_sdiff
 have hnode (i:I):
   w.den*(leadingOrder D (uh4 i)%2)+w.pen (D.k i) (leadingOrder D (uh4 i))<=
   cost (uh4 i)+w.node (D.k i)+(w.i*mark J i+w.m*mark J₄ i):=
  test (atNode F D₁ c G M i) (F.u45 _)
 have hext (x:L)(hx:x∈ext):w.den*(leadingOrder D x%2)<=cost x:=by
  have hout:Outside x:=fun i hi=>
   (Finset.mem_sdiff.mp hx).2 (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,hi⟩)
  have h:=test (outside F D₁ c G x hout) (F.u45 x)
  simpa [Rate.pen,Rate.node,cost] using h
 have hn:=Finset.sum_le_sum (s:=(Finset.univ:Finset I)) (fun i _=>hnode i)
 have hx:=Finset.sum_le_sum (s:=ext) hext
 have hp:(∑ i:I,(w.i*mark J i+w.m*mark J₄ i))=w.i*J.card+w.m*J₄.card:=by
  rw[Finset.sum_add_distrib,<-Finset.mul_sum,<-Finset.mul_sum,sum_mark,sum_mark]
 have all:
    (∑ x∈s,w.den*(leadingOrder D x%2))+w.e*(ujU D).card<=
    (∑ x∈s,cost x)+(w.z*D.n0+w.o*D.n1-w.v*D.n3)+(w.i*J.card+w.m*J₄.card):=by
  rw[<-hs_union,Finset.sum_union hdisj,Finset.sum_union hdisj,Finset.sum_map,Finset.sum_map]
  rw[Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
   hp,sum_pen,sum_node D M.cap] at hn
  linarith only[hn,hx]
 unfold s at all
 rw[<-Finset.mul_sum,hso] at all
 simp only[cost,Mix.eval,Finset.sum_add_distrib,Finset.sum_sub_distrib,<-Finset.mul_sum] at all
 rw[hsa,hsr,hsτ] at all
 exact all
theorem data68(F:NativeRootLevel data)(D₁:Lab data g)
 (c:g^4=Ndom.coeff 1)(qn:q≠0)(x:L)
 (m:0<tauOrder data x->po Ndom x=sourceOrder data x) :
 EarlyInfo68 D₁.j (leadingOrder D x) (ROrder data x) (tauOrder data x) (sourceOrder data x)
   (tt (po q x) (tauOrder data x) (sourceOrder data x)) (amount F D₁ x):=by
 have eq (e:D₁.j<=1):amount F D₁ x=D₁.fee x:=by
  exact if_pos (Or.inr e)
 have f:=uAuC c qn D₁ x
 refine⟨⟨?_,f.firstEven,?_,f.secondEven⟩,?_,?_⟩
 ·intro h;rw[eq (by omega)];exact f.first h
 ·intro h;rw[eq (by omega)];exact f.second h
 · intro level ht
   have hp:0<tauOrder data x:=by omega
   exact(ready c qn x hp (m hp)).jet74 D₁ level ht
 intro hr
 have r:=ready c qn x hr.1 (m hr.1)
 have b:=r.uB7r D₁ (Int.natCast_nonneg _) hr
 refine⟨b.parity,?_,?_,b.shifted⟩
 ·intro h;rw[eq (by omega)];exact b.first h
 ·intro h;rw[eq (by omega)];exact b.second h
private theorem liftDerivative76{x:L}{A V e:FractionRing L[X]}{a m:ℤ}
  (ha:Ge x A a)(hV:Ge x (V+e) (-m))(he:Ge x e 0):
  Ge x (rationalDerivative (A*V)) (min a (a-m)-1):=by
 have p:Ge x (A*(V+e)) (min a (a-m)):=
  (ha.prod hV).weak (by omega)
 have q:Ge x (A*e) (min a (a-m)):=
  (ha.prod he).weak (by omega)
 have z:=p.add q
 have eq:A*(V+e)+A*e=A*V:=by
  rw[mul_add,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 rw[eq] at z
 exact z.diff (Or.inl le_rfl)
private theorem slope_of_pole{x:L}{V:FractionRing L[X]}{k:ℕ}{a H ρ τ y m:ℤ}
  (budget:0<=m->m<=2*(a+2*ρ)+2-(if k=4 then 0 else ufX k))
  (h:Ge x (rationalDerivative V) (min a (a-m)-1))(g:u9T x V a H ρ τ y):
  SlopeGuard k a H ρ τ y:=by
 intro ht ha hb hc
 have hl:min a (-a-4*ρ-2+(if k=4 then 0 else ufX k))-1<=min a (a-m)-1:=by
  by_cases hm:0<=m
  ·have p:=budget hm
   omega
  ·omega
 exact g ht ha hb hc _ (h.weak hl)
private theorem slopeAtNode(G:PlaceInputs D p q r)(cap:∀ i,D.k i<=3)(i:I):
  SlopeGuard (D.k i) (leadingOrder D (uh4 i)) (middleOrder D (uh4 i))
    (ROrder data (uh4 i)) (tauOrder data (uh4 i)) (sourceOrder data (uh4 i)):=by
 obtain⟨liftY,_,_,vn,row,_,_,_⟩:=uAVe data i ((cap i).trans (by decide))
   G.middle G.qNonzero G.pSquare G.qSquare G.rSquare
 let x:=BinaryIRSProfile.domain i
 let m:ℤ:= -ord x (planeValue S+planeMap liftY)
 have ha:Ge (uh4 i) (pol (D.gj 2)) (nodeLeading D i):=by
  right
  rw[pol,extend_algebraMap,ord_algebraMap]
  unfold nodeLeading
  rw[show uh4 i=jK x from rfl,<-eq_rootMultiplicity_map (jK).injective]
 have ve:Ge (uh4 i) (extend jK (planeValue S)+pol liftY) (-m):=by
  right
  rw[pol,<-map_add,show uh4 i=jK x from rfl,ord_extend jK x _ vn]
  dsimp[m]
  omega
 have hu:Ge (uh4 i) (pol liftY) 0:=by
  right
  rw[pol,extend_algebraMap,ord_algebraMap]
  positivity
 have d:=liftDerivative76 ha ve hu
 have g:=node64 G i liftY row
 rw[uAVl,uAi2 D G.middle,uAi3,uAGs,uA96]
 apply slope_of_pole (m:=m) (V:=zv S) ?_ d g
 intro hn
 have hw:=row.plane_pole hn
 rw[row.determinant_order] at hw
 simpa only[m,x,nodeLeading,nodeROrder,if_neg (show D.k i≠4 by have:=cap i;omega)] using hw
private theorem slopeOutside(G:PlaceInputs D p q r)(x:L)(out:Outside x):
  SlopeGuard 4 (leadingOrder D x) (middleOrder D x) (ROrder data x)
   (tauOrder data x) (sourceOrder data x):=by
 obtain⟨liftY,_,row,_⟩:=uA9e data G.middle G.qNonzero G.pSquare G.qSquare G.rSquare x out
 let e:FractionRing L[X]:=algebraMap L[X] (FractionRing L[X]) liftY
 let m:ℤ:= -ord x (extend jK (planeValue S)+e)
 have ha:Ge x (pol (D.gj 2)) (leadingOrder D x):=(po_at x _ D.ucc).ge
 have ve:Ge x (extend jK (planeValue S)+e) (-m):=Or.inr (by dsimp[m];omega)
 have hu:Ge x e 0:=by
  right
  rw[show e=algebraMap L[X] (FractionRing L[X]) liftY from rfl,ord_algebraMap]
  positivity
 have d:=liftDerivative76 ha ve hu
 have g:=uCCC G x liftY row
 rw[uAeI D G.middle x out]
 apply slope_of_pole (k:=4) (m:=m) (V:=zv S) ?_ d g
 intro hn
 have hw:=row.plane_pole
 rw[row.determinant_order] at hw
 rw[if_pos (show (4:ℕ)=4 by rfl),sub_zero]
 change m<=2*(leadingOrder D x+2*ROrder data x)+2
 have hwb:m<=2*(leadingOrder D x+2*ROrder data x):=by
  simpa only[m,e,leadingOrder,ROrder] using hw
 omega
def uBRA(p:Mix)(r:Rate)(h:ℤ)(l j:ℕ):Prop:=
 ∀ {k:ℕ}{a H ρ τ y t φ i m:ℤ},Site k l a H ρ τ y t φ i m->h∣τ ->
 Pole72 a H ρ τ->EarlyInfo68 j a ρ τ y t φ->SlopeGuard k a H ρ τ y ->
 r.den*(a%2)+r.pen k a<=
 p.eval (8*a+20*ρ-8*τ) H a y τ (ucQ h τ) φ+r.node k+(r.i*i+r.m*m)
def uBSl(h A:ℤ)(l j:ℕ)(W n0 n1 v den E i m:ℤ):Prop:=
 ∃ R H Y₀ S U C B:ℤ,Bounds W A R H Y₀ S U C B/\8*U+4*h<=S /\
  ∀ (p:Mix)(r:Rate),uBRA p r h l j->
   r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m
theorem uBTL(F:NativeRootLevel data)(D₁:Lab data g)
 (c:g^4=Ndom.coeff 1)(G:PlaceInputs D p q r){J J₄:Finset I}
 (M:Marks F J J₄)(p0:S.P0=0)(m21:S.M21≠0):
 uBSl F.order (D.gj 2).natDegree (level F D₁) D₁.j (betaWeight D) D.n0 D.n1 D.n3
   (denominator (D.gj 2)).natDegree (ujU D).card J.card J₄.card:=by
 obtain⟨hsa,hsr,hsτ,hsy,hso⟩:=uASD data
 let s:=uoo data
 have he:8*(data.e.natDegree:ℤ)<=(data.source.natDegree:ℤ):=by
  have:=data.degree_source
  clear*-this;omega
 refine⟨spatialDegree data.R,∑ x∈s,middleOrder D x,∑ x∈s,sourceOrder data x,
  data.source.natDegree,data.e.natDegree,∑ x∈s,ucQ F.order (tauOrder data x),∑ x∈s,amount F D₁ x,
  ⟨uAiR data G M.cap,(uAZ3 data G p0 m21).1,hsy,he,uBlE F s,
   Int.natCast_nonneg _,feeSum F D₁ c G.qNonzero,uAZ0 data G⟩,by exact_mod_cast source_residue_bound F,?_⟩
 intro b w test
 let cost (x:L):ℤ:=b.eval (8*leadingOrder D x+20*ROrder data x-8*tauOrder data x)
   (middleOrder D x) (leadingOrder D x) (sourceOrder data x) (tauOrder data x)
   (ucQ F.order (tauOrder data x)) (amount F D₁ x)
 let nodes:Finset L:=(Finset.univ:Finset I).map uh4
 let ext:Finset L:=s \ nodes
 have hnodes_sub:nodes⊆s:=by
  intro x hx
  simp only[s,uoo,Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hx))))
 have hs_union:nodes∪ext=s:=Finset.union_sdiff_of_subset hnodes_sub
 have hdisj:Disjoint nodes ext:=Finset.disjoint_sdiff
 have hnode (i:I):
   w.den*(leadingOrder D (uh4 i)%2)+w.pen (D.k i) (leadingOrder D (uh4 i))<=
   cost (uh4 i)+w.node (D.k i)+(w.i*mark J i+w.m*mark J₄ i):=
  test (atNode F D₁ c G M i) (F.u45 _) (by
   obtain⟨_,_,_,_,_,_,_,h⟩:=uAVe data i ((M.cap i).trans (by decide))
     G.middle G.qNonzero G.pSquare G.qSquare G.rSquare
   rw[uAVl,uAi3,uAGs,uAi2 D G.middle]
   exact h) (data68 F D₁ c G.qNonzero _ (by
    intro ht
    have site:=atNode F D₁ c G M i
    unfold sample at site
    have hy:=site.node (M.cap i)
    rw[po_node,(uAh6 i).2,Nat.cast_one]
    exact(hy.trans (if_pos ht)).symm)) (slopeAtNode G M.cap i)
 have hext (x:L)(hx:x∈ext):w.den*(leadingOrder D x%2)<=cost x:=by
  have hout:Outside x:=fun i hi=>
   (Finset.mem_sdiff.mp hx).2 (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,hi⟩)
  obtain⟨_,_,_,_,raw72⟩:=uAim data G.middle G.qNonzero
   G.pSquare G.qSquare G.rSquare x hout
  have pole:Pole72 (leadingOrder D x) (middleOrder D x) (ROrder data x) (tauOrder data x):=by
   rw[uAeI D G.middle x hout]
   exact raw72
  have site:=outside F D₁ c G x hout
  have h:=test site (F.u45 x) pole (data68 F D₁ c G.qNonzero x (by
   intro ht
   rw[po,Polynomial.rootMultiplicity_eq_zero (u0m x hout),Nat.cast_zero]
   unfold sample at site
   exact((site.out rfl).2.1 ht).symm)) (slopeOutside G x hout)
  simpa [Rate.pen,Rate.node,cost] using h
 have hn:=Finset.sum_le_sum (s:=(Finset.univ:Finset I)) (fun i _=>hnode i)
 have hx:=Finset.sum_le_sum (s:=ext) hext
 have hp:(∑ i:I,(w.i*mark J i+w.m*mark J₄ i))=w.i*J.card+w.m*J₄.card:=by
  rw[Finset.sum_add_distrib,<-Finset.mul_sum,<-Finset.mul_sum,sum_mark,sum_mark]
 have all:
    (∑ x∈s,w.den*(leadingOrder D x%2))+w.e*(ujU D).card<=
    (∑ x∈s,cost x)+(w.z*D.n0+w.o*D.n1-w.v*D.n3)+(w.i*J.card+w.m*J₄.card):=by
  rw[<-hs_union,Finset.sum_union hdisj,Finset.sum_union hdisj,Finset.sum_map,Finset.sum_map]
  rw[Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
   hp,sum_pen,sum_node D M.cap] at hn
  linarith only[hn,hx]
 unfold s at all
 rw[<-Finset.mul_sum,hso] at all
 simp only[cost,Mix.eval,Finset.sum_add_distrib,Finset.sum_sub_distrib,<-Finset.mul_sum] at all
 rw[hsa,hsr,hsτ] at all
 exact all
set_option maxRecDepth 16000 in
theorem sourcePaid78(F:NativeRootLevel data)(D₁:Lab data g)
 (c:g^4=Ndom.coeff 1)(G:PlaceInputs D p q r){J J₄:Finset I}
 (M:Marks F J J₄)(p0:S.P0=0)(m21:S.M21≠0)
 (big:8<=F.j)(jl:3<=level F D₁/\level F D₁<=4):
 Rate.paid rot80 4128510 (betaWeight D) D.n0 D.n1 D.n3
   (denominator (D.gj 2)).natDegree (ujU D).card J.card J₄.card:=by
 obtain⟨hsa,hsr,hsτ,hsy,hso⟩:=uASD data
 let s:=uoo data
 have he:8*(data.e.natDegree:ℤ)<=(data.source.natDegree:ℤ):=by
  have:=data.degree_source
  clear*-this;omega
 have bnd:Bounds (betaWeight D) (D.gj 2).natDegree (spatialDegree data.R)
  (∑ x∈s,middleOrder D x) (∑ x∈s,sourceOrder data x) data.source.natDegree data.e.natDegree
  (∑ x∈s,ucQ F.order (tauOrder data x)) (∑ x∈s,amount F D₁ x):=
  ⟨uAiR data G M.cap,(uAZ3 data G p0 m21).1,hsy,he,uBlE F s,
   Int.natCast_nonneg _,feeSum F D₁ c G.qNonzero,uAZ0 data G⟩
 have large:256<=(F.order:ℤ):=by
  exact_mod_cast (Nat.pow_le_pow_right (by decide:0<2) big)
 let b:=hj80
 let w:=rot80
 let cost (x:L):ℤ:=b.eval (8*leadingOrder D x+20*ROrder data x-8*tauOrder data x)
   (middleOrder D x) (leadingOrder D x) (sourceOrder data x) (tauOrder data x)
   (ucQ F.order (tauOrder data x)) (amount F D₁ x)
 let nodes:Finset L:=(Finset.univ:Finset I).map uh4
 let ext:Finset L:=s \ nodes
 have hnodes_sub:nodes⊆s:=by
  intro x hx
  simp only[s,uoo,Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hx))))
 have hs_union:nodes∪ext=s:=Finset.union_sdiff_of_subset hnodes_sub
 have hdisj:Disjoint nodes ext:=Finset.disjoint_sdiff
 have hnode (i:I):
   w.den*(leadingOrder D (uh4 i)%2)+w.pen (D.k i) (leadingOrder D (uh4 i))<=
   cost (uh4 i)+w.node (D.k i)+(w.i*mark J i+w.m*mark J₄ i)+2020000*sourceOrder data (uh4 i):=by
  have pn:Pole72 (leadingOrder D (uh4 i)) (middleOrder D (uh4 i)) (ROrder data (uh4 i)) (tauOrder data (uh4 i)):=by
   obtain⟨_,_,_,_,_,_,_,h⟩:=uAVe data i ((M.cap i).trans (by decide))
     G.middle G.qNonzero G.pSquare G.qSquare G.rSquare
   rw[uAVl,uAi3,uAGs,uAi2 D G.middle]
   exact h
  simpa only[if_pos (M.cap i)] using highSite80 (atNode F D₁ c G M i) jl large (F.u45 _) pn (slopeAtNode G M.cap i)
 have hext (x:L)(hx:x∈ext):w.den*(leadingOrder D x%2)<=cost x:=by
  have hout:Outside x:=fun i hi=>
   (Finset.mem_sdiff.mp hx).2 (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,hi⟩)
  obtain⟨_,_,_,_,raw72⟩:=uAim data G.middle G.qNonzero
   G.pSquare G.qSquare G.rSquare x hout
  have pole:Pole72 (leadingOrder D x) (middleOrder D x) (ROrder data x) (tauOrder data x):=by
   rw[uAeI D G.middle x hout]
   exact raw72
  have site:=outside F D₁ c G x hout
  have h:=highSite80 site jl large (F.u45 x) pole (slopeOutside G x hout)
  simpa [Rate.pen,Rate.node,cost] using h
 have hn:=Finset.sum_le_sum (s:=(Finset.univ:Finset I)) (fun i _=>hnode i)
 have hx:=Finset.sum_le_sum (s:=ext) hext
 have hp:(∑ i:I,(w.i*mark J i+w.m*mark J₄ i))=w.i*J.card+w.m*J₄.card:=by
  rw[Finset.sum_add_distrib,<-Finset.mul_sum,<-Finset.mul_sum,sum_mark,sum_mark]
 have hyMark:(∑ i:I,2020000*sourceOrder data (uh4 i))=
   2020000*∑ i:I,sourceOrder data (uh4 i):=by rw[Finset.mul_sum]
 have all:
    (∑ x∈s,w.den*(leadingOrder D x%2))+w.e*(ujU D).card<=
    (∑ x∈s,cost x)+(w.z*D.n0+w.o*D.n1-w.v*D.n3)+(w.i*J.card+w.m*J₄.card)+2020000*(∑ i:I,sourceOrder data (uh4 i)):=by
  rw[<-hs_union,Finset.sum_union hdisj,Finset.sum_union hdisj,Finset.sum_map,Finset.sum_map]
  rw[Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
   Finset.sum_add_distrib,hp,hyMark,sum_pen,sum_node D M.cap] at hn
  linarith only[hn,hx]
 unfold s at all
 rw[<-Finset.mul_sum,hso] at all
 simp only[cost,Mix.eval,Finset.sum_add_distrib,Finset.sum_sub_distrib,<-Finset.mul_sum] at all
 rw[hsa,hsr,hsτ] at all
 have source:8*(data.e.natDegree:ℤ)+1024<=data.source.natDegree:=by
  have h:=source_residue_bound F
  clear*-h large
  omega
 exact costHi80 bnd (sourceHalf80 F big) source all
open ucb ucg udD udj ucZ ucV ucK ucu
local notation "K" => BinaryIRSProfile.Field
theorem exceptionalLeadExact76{D:ubN}{S:ubh D}{p q r:K[X]}
  (data:NativeFlatBetaData S p q r)(G:PlaceInputs D p q r)
  (p0:S.P0=0)(m21:S.M21≠0):
  2*((ujU D).card:ℤ)<=((D.gj 2).natDegree:ℤ)+(denominator (D.gj 2)).natDegree:=by
 let w:J60.Rate:=⟨0,0,0,0,0,2,0⟩
 have nodes:(Finset.univ:Finset I).map uh4⊆uoo data:=by
  intro x hx
  simp only[uoo,Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hx))))
 have hn (i:I):
   w.pen (D.k i) (leadingOrder D (uh4 i))<=
     leadingOrder D (uh4 i)+leadingOrder D (uh4 i)%2:=by
  have ha:0<=leadingOrder D (uh4 i):=Int.natCast_nonneg _
  unfold J60.Rate.pen
  dsimp [w]
  split_ifs<;>omega
 have hsum:=Finset.sum_le_sum (s:=(Finset.univ:Finset I)) (fun i _=>hn i)
 have hb:=Finset.sum_le_sum_of_subset_of_nonneg nodes
   (fun x _ _=>show 0<=leadingOrder D x+leadingOrder D x%2 from by
    have ha:0<=leadingOrder D x:=Int.natCast_nonneg _
    omega)
 rw[Finset.sum_map] at hb
 have hs:=hsum.trans hb
 rw[J60.sum_pen,Finset.sum_add_distrib] at hs
 obtain⟨ha,_,_,_,ho⟩:=uASD data
 rw[ha,ho] at hs
 change 2*((ujU D).card:ℤ)<=_ at hs
 exact hs
theorem gapCap76{u₀ u₁:I->K}{q:ℕ}{f:Model u₀ u₁ q}
  {z:K}{P:K[X]}{Az:Finset I}(d:NativeAt f z P Az)
  (cap:∀ i,f.k i<=3)(many:ueX.A6430<=Az.card):
  G_val f.WF f.k Az<=(f.WF:ℤ)-5242874+4*count f.k 0+2*count f.k 1-
   2*count f.k 3-235203:=by
 have split (i:I):
   2*(f.k i:ℤ)-1=3-(if f.k i=0 then 4 else 0)-
    (if f.k i=1 then 2 else 0)+(if f.k i=3 then 2 else 0):=by
  have hi:=cap i
  interval_cases f.k i<;>decide
 have forced:=uADf.upI d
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
 have manyZ:(1476501:ℤ)<=Az.card:=by exact_mod_cast many
 have h0:((Az.filter (fun i=>f.k i=0)).card:ℤ)<=count f.k 0:=by exact_mod_cast one 0
 have h1:((Az.filter (fun i=>f.k i=1)).card:ℤ)<=count f.k 1:=by exact_mod_cast one 1
 linarith only[manyZ,h0,h1]
open ubQ.Jet60
private theorem smallGeoSite{k l:ℕ}{a H r τ y t p i m:ℤ}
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
private theorem wideGeoSite{k l:ℕ}{a H r τ y t p i m:ℤ}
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
def Geo76(W n0 n1 v den E:ℤ):Prop:=
 2097176+E+16*v<=8*W+12*n0+7*n1 /\
 4194354+4*E+31*v<=17*W+26*n0+16*n1+den
theorem invoiceGeo76{W A R H Y₀ S U C B n0 n1 v den E i m h:ℤ}{l j:ℕ}
  (bounds:Bounds W A R H Y₀ S U C B)(sites:2*E<=A+den)
  (invoice:∀ (p:Mix)(r:Rate),uBRA p r h l j->
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m):
  Geo76 W n0 n1 v den E:=by
 have h₀:=invoice ⟨1,0,0,1,0,0,0⟩ ⟨12,7,16,0,0,1,0⟩ (by
  intro k a H r τ y t φ i m s _ _ _ _
  have hs:=smallGeoSite s
  simp [Rate.pen,Rate.node,Mix.eval]
  linarith only[hs])
 have h₁:=invoice ⟨2,1,-1,2,0,0,0⟩ ⟨26,16,31,0,0,2,0⟩ (by
  intro k a H r τ y t φ i m s _ _ _ _
  have hs:=wideGeoSite s
  simp [Rate.pen,Rate.node,Mix.eval]
  linarith only[hs])
 obtain⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=bounds
 simp [Rate.total,Mix.eval] at h₀ h₁
 exact⟨by linarith only[h₀,hu,hy],by linarith only[h₁,hu,hy,hm,sites]⟩
theorem numeratorCapTight76{D:ubN}{S:ubh D}{p q r:Fld[X]}
  {data:NativeFlatBetaData S p q r}(G:PlaceInputs D p q r)
  (cap:∀ i,D.k i<=3):
  4*(data.e.natDegree:ℤ)<=betaWeight D+D.n0+D.n1:=by
 let w:Rate:=⟨1,1,0,0,0,0,0⟩
 let nodes:Finset L:=(Finset.univ:Finset BinaryIRSProfile.Index).map uh4
 let ext:=uoo data \ nodes
 have sub:nodes⊆uoo data:=by
  intro x hx
  simp only[uoo,Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hx))))
 have union:nodes∪ext=uoo data:=Finset.union_sdiff_of_subset sub
 have disj:Disjoint nodes ext:=Finset.disjoint_sdiff
 have row (x:L):=
  uCZl data G.middle G.qNonzero G.pSquare G.qSquare G.rSquare
    (fun i=>(cap i).trans (by decide)) x
 have node (i:BinaryIRSProfile.Index):
    4*tauOrder data (uh4 i)<=((q.map jK).rootMultiplicity (uh4 i):ℤ)+w.node (D.k i):=by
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
    simp [w,Rate.node,hk']<;>(try have hhh:=hz (by omega))<;>
    split_ifs at hy<;>omega
  ·exact(out i rfl).elim
 have off (x:L)(hx:x∈ext):
    4*tauOrder data x<=((q.map jK).rootMultiplicity x:ℤ):=by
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
 rw[Finset.sum_add_distrib,sum_node D cap] at hn
 dsimp [w] at hn
 have full:=add_le_add hn he
 rw[<-Finset.sum_map (f:=fun x=>4*tauOrder data x) (e:=uh4),
  <-Finset.sum_map (f:=fun x=>((q.map jK).rootMultiplicity x:ℤ)) (e:=uh4)] at full
 change (∑ x∈nodes,4*tauOrder data x)+(∑ x∈ext,4*tauOrder data x)<=
  ((∑ x∈nodes,(((q.map jK).rootMultiplicity x):ℤ))+(1*(D.n0:ℤ)+1*(D.n1:ℤ)-0*(D.n3:ℤ)))+
    ∑ x∈ext,(((q.map jK).rootMultiplicity x):ℤ) at full
 rw[add_right_comm,<-Finset.sum_union disj,<-Finset.sum_union disj,union,<-Finset.mul_sum,(uASD data).2.2.1] at full
 have hq:=natDegree_derivative_le (D.gj 2*D.gj 1)
 rw[<-G.qSquare,natDegree_pow] at hq
 have deg2:=D.uh3 2
 have deg1:=D.uh3 1
 have wf:=D.hWF_lo
 norm_num [wY] at deg1 deg2 wf
 have qcap:(q.natDegree:ℤ)<=1048576+betaWeight D:=by
  unfold betaWeight
  have hq':=(hq.trans (Nat.sub_le _ _)).trans natDegree_mul_le
  omega
 have mulsum:=uj9 (q.map jK) (uoo data)
 rw[natDegree_map_eq_of_injective (jK).injective] at mulsum
 have deg:(∑ x∈uoo data,(((q.map jK).rootMultiplicity x):ℤ))<=q.natDegree:=by exact_mod_cast mulsum
 linarith only[full,qcap,deg]
theorem uBYhEnvelope76{W A R H Y₀ S U C B n0 n1 v den E i m:ℤ}
 (b:Bounds W A R H Y₀ S U C B)(uc:4*U<=W+n0+n1)
 (paid:(⟨6291243,3014490,3936928,1003588,56791,279000,224671⟩:Rate).total
  ((⟨315536,1475712,0,-191351,-1477322,2766709,0⟩:Mix).eval
   (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m):
  boostedPaid76 ⟨6291243,3014490,3936928,1003588,56791,279000,224671⟩
   4001610 1000 W n0 n1 v den E i m:=by
 obtain⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold boostedPaid76
 simp only[Rate.total,Mix.eval] at paid
 norm_num
 rcases ha with ha|ha<;>linarith only[hm,hu,hy,he,hc,hn,hb,ha,paid,uc]
theorem uBYhBoostEnvelope76{W A R H Y₀ S U C B n0 n1 v den E i m:ℤ}
 (b:Bounds W A R H Y₀ S U C B)(uc:4*U<=W+n0+n1)
 (paid:(⟨6291243,3014490,3936928,979588,56791,271000,224671⟩:Rate).total
  ((⟨315536,1475712,0,-193351,-1493322,2782709,0⟩:Mix).eval
   (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m):
  boostedPaid76 ⟨6291243,3014490,3936928,979588,56791,271000,224671⟩
   4017610 1000 W n0 n1 v den E i m:=by
 obtain⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold boostedPaid76
 simp only[Rate.total,Mix.eval] at paid
 norm_num
 rcases ha with ha|ha<;>linarith only[hm,hu,hy,he,hc,hn,hb,ha,paid,uc]
def NativeTest76(p:Mix)(r:Rate)(h:ℤ)(l j:ℕ):Prop:=
 ∀ {k:ℕ}{a H ρ τ y t φ i m:ℤ},Site k l a H ρ τ y t φ i m->h∣τ ->
 Pole72 a H ρ τ->EarlyInfo68 j a ρ τ y t φ->SlopeGuard k a H ρ τ y ->
 r.den*(a%2)+r.pen k a<=
 p.eval (8*a+20*ρ-8*τ) H a y τ (ucQ76 h τ) φ+r.node k+(r.i*i+r.m*m)
def NativeCharge76(h:ℤ)(l j:ℕ)(W n0 n1 v den E i m:ℤ):Prop:=
 ∃ A R H Y₀ S U C B:ℤ,Bounds W A R H Y₀ S U C B/\4*U<=W+n0+n1/\S<=2097152+8*U /\
  ∀ (p:Mix)(r:Rate),NativeTest76 p r h l j->
   r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m
theorem nativeCharge76(F:NativeRootLevel data)(D₁:Lab data g)
 (c:g^4=Ndom.coeff 1)(G:PlaceInputs D p q r){J J₄:Finset I}
 (M:Marks F J J₄)(p0:S.P0=0)(m21:S.M21≠0):
 NativeCharge76 F.order (level F D₁) D₁.j (betaWeight D) D.n0 D.n1 D.n3
   (denominator (D.gj 2)).natDegree (ujU D).card J.card J₄.card:=by
 obtain⟨hsa,hsr,hsτ,hsy,hso⟩:=uASD data
 let s:=uoo data
 have he:8*(data.e.natDegree:ℤ)<=(data.source.natDegree:ℤ):=by
  have:=data.degree_source
  clear*-this;omega
 refine⟨(D.gj 2).natDegree,spatialDegree data.R,∑ x∈s,middleOrder D x,∑ x∈s,sourceOrder data x,
  data.source.natDegree,data.e.natDegree,∑ x∈s,ucQ76 F.order (tauOrder data x),∑ x∈s,amount F D₁ x,
  ⟨uAiR data G M.cap,(uAZ3 data G p0 m21).1,hsy,he,uBlE76 F s,
   Int.natCast_nonneg _,feeSum F D₁ c G.qNonzero,uAZ0 data G⟩,numeratorCapTight76 (data:=data) G M.cap,?_,?_⟩
 ·have hs:=natDegree_add_le (Ndom*data.e^8) (data.d^8)
  rw[<-data.source_form,natDegree_mul (show Ndom≠0 from fun eq=>by
   have hh:=udu
   rw[eq,natDegree_zero] at hh
   omega) (pow_ne_zero _ data.e_ne),natDegree_pow,natDegree_pow,udu,data.degree_d] at hs
  omega
 ·intro b w test
  let cost (x:L):ℤ:=b.eval (8*leadingOrder D x+20*ROrder data x-8*tauOrder data x)
    (middleOrder D x) (leadingOrder D x) (sourceOrder data x) (tauOrder data x)
    (ucQ76 F.order (tauOrder data x)) (amount F D₁ x)
  let nodes:Finset L:=(Finset.univ:Finset I).map uh4
  let ext:Finset L:=s \ nodes
  have hnodes_sub:nodes⊆s:=by
   intro x hx
   simp only[s,uoo,Finset.mem_union]
   exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hx))))
  have hs_union:nodes∪ext=s:=Finset.union_sdiff_of_subset hnodes_sub
  have hdisj:Disjoint nodes ext:=Finset.disjoint_sdiff
  have hnode (i:I):
    w.den*(leadingOrder D (uh4 i)%2)+w.pen (D.k i) (leadingOrder D (uh4 i))<=
    cost (uh4 i)+w.node (D.k i)+(w.i*mark J i+w.m*mark J₄ i):=
   test (atNode F D₁ c G M i) (F.u45 _) (by
    obtain⟨_,_,_,_,_,_,_,h⟩:=uAVe data i ((M.cap i).trans (by decide))
      G.middle G.qNonzero G.pSquare G.qSquare G.rSquare
    rw[uAVl,uAi3,uAGs,uAi2 D G.middle]
    exact h) (data68 F D₁ c G.qNonzero _ (by
     intro ht
     have site:=atNode F D₁ c G M i
     unfold sample at site
     have hy:=site.node (M.cap i)
     rw[po_node,(uAh6 i).2,Nat.cast_one]
     exact(hy.trans (if_pos ht)).symm)) (slopeAtNode G M.cap i)
  have hext (x:L)(hx:x∈ext):w.den*(leadingOrder D x%2)<=cost x:=by
   have hout:Outside x:=fun i hi=>
    (Finset.mem_sdiff.mp hx).2 (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,hi⟩)
   obtain⟨_,_,_,_,raw72⟩:=uAim data G.middle G.qNonzero
    G.pSquare G.qSquare G.rSquare x hout
   have pole:Pole72 (leadingOrder D x) (middleOrder D x) (ROrder data x) (tauOrder data x):=by
    rw[uAeI D G.middle x hout]
    exact raw72
   have site:=outside F D₁ c G x hout
   have h:=test site (F.u45 x) pole (data68 F D₁ c G.qNonzero x (by
    intro ht
    rw[po,Polynomial.rootMultiplicity_eq_zero (u0m x hout),Nat.cast_zero]
    unfold sample at site
    exact((site.out rfl).2.1 ht).symm)) (slopeOutside G x hout)
   simpa [Rate.pen,Rate.node,cost] using h
  have hn:=Finset.sum_le_sum (s:=(Finset.univ:Finset I)) (fun i _=>hnode i)
  have hx:=Finset.sum_le_sum (s:=ext) hext
  have hp:(∑ i:I,(w.i*mark J i+w.m*mark J₄ i))=w.i*J.card+w.m*J₄.card:=by
   rw[Finset.sum_add_distrib,<-Finset.mul_sum,<-Finset.mul_sum,sum_mark,sum_mark]
  have all:
     (∑ x∈s,w.den*(leadingOrder D x%2))+w.e*(ujU D).card<=
     (∑ x∈s,cost x)+(w.z*D.n0+w.o*D.n1-w.v*D.n3)+(w.i*J.card+w.m*J₄.card):=by
   rw[<-hs_union,Finset.sum_union hdisj,Finset.sum_union hdisj,Finset.sum_map,Finset.sum_map]
   rw[Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
    hp,sum_pen,sum_node D M.cap] at hn
   linarith only[hn,hx]
  unfold s at all
  rw[<-Finset.mul_sum,hso] at all
  simp only[cost,Mix.eval,Finset.sum_add_distrib,Finset.sum_sub_distrib,<-Finset.mul_sum] at all
  rw[hsa,hsr,hsτ] at all
  exact all
structure FourRates76 (W n0 n1 v den E i m:ℤ):Prop where
 bpfour1:boostedPaid76 bpRfour1 3999992 0 W n0 n1 v den E i m
 bpfour2:boostedPaid76 bpRfour2 3999995 0 W n0 n1 v den E i m
 bpfour3:boostedPaid76 bpRfour3 3999993 0 W n0 n1 v den E i m
 bpfour4:boostedPaid76 bpRfour4 3999990 0 W n0 n1 v den E i m
 bpfour5:boostedPaid76 bxRfour5 4200000 0 W n0 n1 v den E i m
theorem fourRates76(F:NativeRootLevel data)(D₁:Lab data g)
 (c:g^4=Ndom.coeff 1)(G:PlaceInputs D p q r){J J₄:Finset I}
 (M:Marks F J J₄)(p0:S.P0=0)(m21:S.M21≠0)
 (h:(F.order:ℤ)=4)(jl:3<=level F D₁ /\ level F D₁<=4):
 FourRates76 (betaWeight D) D.n0 D.n1 D.n3 (denominator (D.gj 2)).natDegree (ujU D).card J.card J₄.card:=by
 obtain⟨A,R,H,Y₀,S₀,U,C,B,bnd,uc,sc,invoice⟩:=nativeCharge76 F D₁ c G M p0 m21
 refine⟨bpEfour1 bnd uc sc ?_,
  bpEfour2 bnd uc sc ?_,
  bpEfour3 bnd uc sc ?_,
  bpEfour4 bnd uc sc ?_,
  bxEfour5 bnd uc sc ?_⟩
 ·exact invoice _ _ (fun s dv _ _ _=>bpCfour1 h jl s dv)
 ·exact invoice _ _ (fun s dv _ _ _=>bpCfour2 h jl s dv)
 ·exact invoice _ _ (fun s dv _ _ _=>bpCfour3 h jl s dv)
 ·exact invoice _ _ (fun s dv _ _ _=>bpCfour4 h jl s dv)
 ·exact invoice _ _ (fun s dv _ _ _=>bxCfour5 h jl s dv)
end
end ProximityPrize.SubmissionBinaryLower.ufn.J60
end UnitBetaResult60
end ProofsBetaClose62
