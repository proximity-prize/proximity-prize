import ProximityPrize.SubmissionBinaryLower.CrossPlan431
set_option Elab.async false
set_option linter.all false
section UnitGroupOfExteriorGraphCapture6411
section
namespace ProximityPrize.SubmissionBinaryLower.uACy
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
set_option maxHeartbeats 1950000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private def _cfg:UgZCore.Cfg :=
  ⟨6200,2600,1100,1550,350,17917,28317,30629275999,419168400,360670054,360779254,0x52619e72dbac8000,false,0,3,
   ⟨true,1601,11331021357,173,90,427995,16450211895,27779136100,0,0⟩,⟨true,1601,11331021357,173,90,427995,16450211895,47334273248,0,0⟩,
   46595759,477990942522,2931022900,0x6f4a7320f516f06,0x15f144c2265e07382e0,0x333a73948ce308ec2,56326199402200,3811062102900,
   46567443,477584051308,2927642900,0x6f323277e46f667,0x15eb28a22fb68f27f68,0x332842c08073a526a,56248070704800,3805203437100,
   81944616000,415104864363150,81918911100,414943036959750,81890056000,414743216254850,92366802425,489104791669700,92276200374,488468537024202,116845471550,676353078219450,116738632749,675536824246452,132936943025,808923538149300,132782919022,807673826773658⟩
abbrev affineWeight:=_cfg.affineWeight
abbrev rawMargin:=_cfg.rawMargin
abbrev udx:=_cfg.udx
private lemma _cert:UgZCore.Cert _cfg :=
  ⟨ufc,ufa,(by decide +kernel),(by decide +kernel),(.inl rfl),by decide +kernel,uA6M,uA6L,uA6K,uA6r,uA6q,uA7b,uA7a,uA7p,uA7o⟩
private lemma _aw : _cfg.checkAW 21513613275 2600 21508370400 2599 22924318399 (-2200) 900 (-1500) = true:=by decide +kernel
private lemma _rm10 : _cfg.checkRM 1 5 0 (-0x10f50717c35539deeba) 0x3baaf7afed33da 0x93e14fdde5eb94 0x49ef24918fe2ac (-0x447bedf9354ba2) 383355905266750 (-0x454acdb31af0c) = true:=by decide +kernel
private lemma _rm11 : _cfg.checkRM 1 42 0 (-0x10f5432884470a68f24) 0x3baaf7493a611b 0x93e18eff8b3c16 0x49ef64327af286 (-0x447a3f963a6430) 382301898534100 (-0x454c613bc3ef0) = true:=by decide +kernel
private lemma _rm12 : _cfg.checkRM 1 42 37 (-0x10f59cc9cc12e905f30) 0x3baade10afd137 0x93e1cf0eb06316 0x49efa441a01986 (-0x447a59caf822b0) 382489488534100 (-0x454939b32db88) = true:=by decide +kernel
private lemma _rm20 : _cfg.checkRM 2 10 0 (-0x21ea0e2ebccaa7ad150) 0x7755ef5d13d7a1 83249109320520406 0x93de491faf577e (-0x88f7dbef3b07a8) 766711809470900 (-0x8a959b62fcaf8) = true:=by decide +kernel
private lemma _rm21 : _cfg.checkRM 2 84 0 (-0x21ea86503eae48c1224) 0x7755ee8fae3223 83249651615364058 0x93dec861857732 (-0x88f47f294538c4) 764603796005600 (-0x8a98c2744eac0) = true:=by decide +kernel
private lemma _rm22 : _cfg.checkRM 2 84 74 (-0x21eb3992ce4605fb23c) 0x7755bc1e99125b 83250201879364058 0x93df487fcfc532 (-0x88f4b392c0b5c4) 764978976005600 (-0x8a927363223f0) = true:=by decide +kernel
lemma cross_pass (q:ℕ)(j:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)(b:0<=n₀)(c:0<=n₁)(g:0<=n₃)(e:0<=E)(h:0<=tau)(k:t+2*(n₀+n₁)<=531401)(d:E+3*n₃<=289412)(a:1000*t+1317*(n₀+n₁)<=322680000+1145*n₃)(upper:t<=428636)(f:tau<=t)(i:298041*1000000<=1000000*t+2478426*n₀+1239127*n₁-1147673*n₃-72576*tau+22780*E):
  udx q t n₀ n₁ n₃ E tau:=by refine ⟨?_,?_,?_,?_,?_⟩;{apply UgZCore.aw1_of_check _aw;linarith only[b,c,g,e,h,d,a,upper,f,k]};{apply UgZCore.aw2_of_check _aw;linarith only[b,c,g,e,h,d,a,upper,f,k]};{rcases j with rfl | rfl;{rw[UgZCore.rawMargin_of_check _rm10];linarith only[i,b,c,g,e,h,d,f,upper,a]};{rw[UgZCore.rawMargin_of_check _rm20];linarith only[i,b,c,g,e,h,d,f,upper,a]}};{rcases j with rfl | rfl;{rw[UgZCore.rawMargin_of_check _rm11];linarith only[i,b,c,g,e,h,d,f,upper,a]};{rw[UgZCore.rawMargin_of_check _rm21];linarith only[i,b,c,g,e,h,d,f,upper,a]}};{rcases j with rfl | rfl;{rw[UgZCore.rawMargin_of_check _rm12];linarith only[i,b,c,g,e,h,d,f,upper,a]};{rw[UgZCore.rawMargin_of_check _rm22];linarith only[i,b,c,g,e,h,d,f,upper,a]}}
lemma ugZ {u₀ u₁:I->K} {q:ℕ}(l:q=1\/q=2)(f:Model u₀ u₁ q)(b:ResidualWindow f)(c: ∀ i,f.k i<=3)(j:f.WF<=5671510)(n3:(three f).card<=96471)(d:K[X][X])(h:IsReduced ((f.F.coeff 1).coeff 4) d)(S:Finset K)(P:K->K[X])(Az:K->Finset I)(a: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))(g: ∀ z∈S,G_val f.WF f.k (Az z)<83301)(e:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (0x52619e72dbac8000*q+2097152*(42*q)):=UgZCore.ugZ _cert rfl rfl l f b c j n3 d h S P Az a g e
end ProximityPrize.SubmissionBinaryLower.uACy
section
open Polynomial
namespace ProximityPrize.SubmissionBinaryLower.uda
open ubi ubw ucq ucK
open umc up3 ucT.Weighted ucV
open scoped Classical BigOperators
variable {K:Type} [Field K] [CharP K 2] {I:Type*} [DecidableEq I]
local notation "Tri" => BiPoly (Polynomial K)
local notation (priority := high) "X" => Polynomial.X
noncomputable def umZ:K[X] →+* Tri:=C.comp (Polynomial.mapRingHom C)
lemma uDcz {p:K[X]}(a:p≠0):umZ p≠0:=
 C_ne_zero.mpr ((Polynomial.map_ne_zero_iff C_injective).mpr a)
lemma uDc0 (p:K[X])(a:p≠0)(w:ℕ):
  ubm (umZ p) w=p.natDegree:=by rw[show umZ p=C (p.map C) from rfl,weight_C];{exact natDegree_map_eq_of_injective C_injective p};{exact (Polynomial.map_ne_zero_iff C_injective).mpr a}
lemma uBN6 (p:K[X])(z:K)(P:K[X]):
  BCHKSSubstitutionVanish.triEval (umZ p) z P=p:=by
 rw[<-uiw.uAP2];have h:(evalRingHom z).comp C=RingHom.id K:=by ext c;simp
 simp[umZ,uiw.triEvalHom,Polynomial.map_map,h]
lemma uDcy (p:K[X]) {a:K}(b:p.eval a≠0)(y:K[X]):
  lineOrd (umZ p) a y=0:=by
 have ev:evalXAt (umZ p) a=C (C (p.eval a)):=by
  simp[evalXAt,umZ,eval_map,eval₂_at_apply]
 have ne:evalXAt (umZ p) a≠0:=by rw[ev];simpa using b
 exact Nat.eq_zero_of_le_zero ((uAh0 a y ne).trans_eq (natDegree_C _))
lemma uAsO (p:K[X])(a:K)(b:p.eval a≠0):
  IsCoprime ((X:K[X])-C a) p:=by apply (irreducible_X_sub_C a).coprime_iff_not_dvd.mpr;exact fun h=> b (dvd_iff_isRoot.mp h)
lemma uCCJ (p:K[X])(e:p≠0)(x:I↪K)(S:Finset I)(b n w cap g:ℕ)(f: ∀ i,p.eval (x i)≠0)(Q:Tri)(k:Q≠0)(o:locator x S b∣Q)(l:umZ (p^n)∣Q)(q:ubm Q w<=cap+n*p.natDegree)(r: ∀ j a,((Q.coeff j).coeff a).natDegree<= g):
  ∃ U:Tri,U≠0/\Q=locator x S b*umZ (p^n)*U /\
   U.natDegree<=Q.natDegree/\ubm U w+2*b*S.card<= cap /\
   (∀ j a,((U.coeff j).coeff a).natDegree<= g) /\
   (∀ i (y:K[X]),lineOrd Q (x i) y<=(if i∈S then 2*b else 0)+lineOrd U (x i) y) /\
   ∀ (z:K)(P:K[X]),BCHKSSubstitutionVanish.triEval Q z P=0->BCHKSSubstitutionVanish.triEval U z P=0:=by
 classical
 have co:IsCoprime (locator x S b) (umZ (p^n)):=by
  apply IsCoprime.prod_left;intro i hi;have h:=((uAsO p (x i) (f i)).pow (m:=2*b) (n:=n)).map umZ;simpa [umZ,fibre] using h
 obtain ⟨U,eq⟩:=co.mul_dvd o l;have un:U≠0:=fun h=> k (by rw[eq,h,mul_zero])
 have en:=uDcz (pow_ne_zero n e);have d:=loc_ne x S b;have c:=mul_ne_zero d en;refine ⟨U,un,eq,?_,?_,u8K Q _ U k eq _ r,?_,?_⟩
 .rw[eq,natDegree_mul c un];omega
 .rw[eq,uwM _ _ _ c un,uwM _ _ _ d en,
   uAQC,uDc0 _ (pow_ne_zero n e),natDegree_pow] at q
  omega
 .intro i y
  rw[eq,u7g c un,u7g d en,uDcy (p^n) (by simpa using pow_ne_zero n (f i)) y,add_zero]
  exact Nat.add_le_add_right (ord_le x S b i y) _
 .intro z P root
  rw[eq,uiw.u89,uiw.u89,uBN6] at root;exact (mul_eq_zero.mp root).resolve_left (mul_ne_zero (curve_ne x S b z P) (pow_ne_zero n e))
lemma uD2P [Fintype I](x:I↪K)(p Q:K[X])(e:p≠0)(b: ∀ i,p.eval (x i)≠0)(n:ℕ)(m:I->ℕ)(d: ∀ i,(X-C (x i))^(m i)∣Q)(extra:p^n∣Q)(a:Q.natDegree<(∑ i,m i)+n*p.natDegree):Q=0:=by
 classical
 obtain ⟨U,eq⟩:=extra
 by_contra qn
 have un:U≠0:=fun h=> qn (by rw[eq,h,mul_zero])
 have c (i:I):(X-C (x i))^(m i)∣U:=by
  have h:=(uAsO p (x i) (b i)).pow (m:=m i) (n:=n);apply h.dvd_of_dvd_mul_left;exact eq ▸ d i
 rw[eq,natDegree_mul (pow_ne_zero n e) un,natDegree_pow] at a;exact un (ueP.uAYC x U m c (by omega))
end ProximityPrize.SubmissionBinaryLower.uda
end
namespace ProximityPrize.SubmissionBinaryLower.uda
open Polynomial ubi ubw ucq
open ucK uck ucz ubo ujb
open udC ukL ucV BCHKSSubstitutionVanish
open scoped BigOperators Classical
set_option maxHeartbeats 1950000
set_option maxRecDepth 5500
local notation (priority := high) "X" => Polynomial.X
variable {K:Type} [Field K] [CharP K 2] {I R E:Type*} [Fintype I] [Fintype R]
lemma uCMt (F G:ContactPoly (Polynomial K))(a:K[X])(z:K)(P:K[X])(s n:ℕ)(e:F.natDegree<=1)(f:G.natDegree<= s)(d:evalContact (ubu F z) P=0)(un:IsCoprime a (((ubu F z).coeff 1).eval P))(c:umZ (a^n)∣resultant F G 1 s):
  a^n∣evalContact (ubu G z) P:=by
 obtain ⟨v,hv⟩:=c;let φ:=Polynomial.mapRingHom (Polynomial.mapRingHom (evalRingHom z));have h:=congrArg (fun Q=> (φ Q).eval P) hv
 have b:(φ (resultant F G 1 s)).eval P =
   ((ubu F z).coeff 1).eval P^s*evalContact (ubu G z) P:=by
  rw[<-Polynomial.resultant_map_map F G 1 s φ]
  exact ul7.uzM (ubu F z) (ubu G z) P s
   (natDegree_map_le.trans e) (natDegree_map_le.trans f) d
 change (φ (resultant F G 1 s)).eval P=(φ (umZ (a^n)*v)).eval P at h;rw[b,map_mul,eval_mul] at h;change _=BCHKSSubstitutionVanish.triEval (umZ (a^n)) z P*_ at h;rw[uBN6] at h;exact un.pow.dvd_of_dvd_mul_left ⟨_,h⟩
lemma uBXK {w W WF s q T H J:ℕ}(hw:1< w)(hs:1<= s)(x:I↪K)(y:I-> K[X])(c:R-> I)(ex:E-> I)(k m b:I->ℕ)(o aa:R->ℕ)(be er:E->ℕ)(ar: ∀ i,b i≠0 ->
   (∃ r:R,c r=i/\o r=b i)\/(∃ r:E,ex r=i/\be r=b i))(f:KerDIdx w WF 1-> K[X])(F:ContactPoly (Polynomial K))(ab:F=∑ e,cC (f e)*ucS e.1)(height:mixed q F<= H)(ay:Irreducible F)(t:F.natDegree=1)(ax:contactDeriv F=0)(quartic:(F.coeff 1).natDegree=4)(az: ∀ i,twOrdGE (localized (x i) (y i) f) (k i))(ai: ∀ r,2*aa r+3*s<= resultantOrder (m (c r)) (k (c r)) s)(ae: ∀ r,ordinateHom (x (c r)) (y (c r)) (F.coeff 1)=
   monomial 4 (und.quartic F (x (c r))))(ag: ∀ r,evalXAt (F.coeff 1) (x (c r))≠0)(u:Global K w W s q T)(v:Aux K m k s 1 q T H)(g:K[X])(pn:g≠0)(aq: ∀ i,g.eval (x i)≠0)(extra:ℕ)(av:umZ (g^extra)∣resultant F (source q T u) 1 s)(aB:resultant F (source q T u) 1 s≠0)(au:(resultant F (source q T u) 1 s).natDegree<= J+4*s)(ad: ∀ i,twOrdGE (localized (x i) (y i) (decode (width q T) u)-
    localized (x i) (y i) f*multiplier (decode (localWidth q (T-H)) (v i))) (m i))(aj: ∀ r,∀ l< o r,∀ j,2*aa r+3*s<=2*l+j->j<= J+4*s ->
   ((ubo.phi F (x (c r)) (y (c r)) u).coeff j).coeff (2*l)=0)(L:E-> Fibre K)(al: ∀ r,(localized (x (ex r)) (y (ex r)) f).coeff 0=
   (X:Fibre K)^(er r)*L r)(ak: ∀ r,remainderConditions (localized (x (ex r)) (y (ex r)) f)
   ((X:Fibre K)^(er r)) (L r) (be r) (ug8.localSource (x (ex r)) (y (ex r)) u)):
  ∃ excluded:Finset K,excluded.card<= Fintype.card R*H /\
   (∀ j a,(((resultant F (source q T u) 1 s).coeff j).coeff a).natDegree<= T+s*H) /\
   (∀ i,OrdGE (resultant F (source q T u) 1 s) (x i) (y i) (resultantOrder (m i) (k i) s)) /\
   ∀ z∉excluded,∀ P:K[X],P.natDegree<= w->evalContact (ubu F z) P=0 ->
    IsCoprime g (((ubu F z).coeff 1).eval P) ->
    W<(∑ i,if P.eval (x i)=(y i).eval z then 2*m i else 2*b i)+extra*g.natDegree ->
    triEval (resultant F (source q T u) 1 s) z P=0:=by
 classical
 let G:=source q T u;let Q:=resultant F G 1 s;have ah:0< w:=by omega
 obtain ⟨Gi,Gs,Gw,Gz⟩:=unI ah u;have ap:F.coeff 1≠0:=by rw[<-t,coeff_natDegree];exact leadingCoeff_ne_zero.mpr ay.ne_zero
 have af (i:I):OrdGE Q (x i) (y i) (resultantOrder (m i) (k i) s):=by
  change OrdGE (resultant F G 1 s) (x i) (y i) _;rw[ab]
  have p:=u2Y ah hs (x i) (y i) f (decode (width q T) u)
   (decode (localWidth q (T-H)) (v i)) (ab ▸ ap) (az i) (ad i)
  simpa only[G,source,resultantOrder] using p
 have an (r:R):OrdGE Q (x (c r)) (y (c r)) (2*aa r+3*s):=by
  intro a j small;exact af (c r) a j (small.trans_le (ai r))
 obtain ⟨excluded,count,safe⟩:=u1O.excluded F q H height
  (fun r:R=> x (c r)) Finset.univ
  (fun r _=> u1O.uAVn F _ _ (ag r) (ae r))
 have loc (r:R):C ((X:(Polynomial K)[X])-C (C (x (c r))))^(2*o r)∣Q:=by
  apply ut1.u5O F G (x (c r)) (y (c r)) (aa r) (o r) s J
   t.le Gs ax Gi _ au (an r) (aj r)
  rintro ⟨a,h⟩;exact ag r (by simp[evalXAt,h])
 have aw (j a:ℕ):((Q.coeff j).coeff a).natDegree<= T+s*H:=by
  apply natDegree_le_iff_coeff_eq_zero.mpr;intro n hn
  by_contra ne
  have h:=ubo.uv9 F G q H T s height Gz a j n ne;simp only[Nat.zero_mul,Nat.zero_add,Nat.one_mul] at h;omega
 refine ⟨excluded,by simpa only[Finset.card_univ] using count,aw,af,?_⟩
 intro z hz P pd onF units load;let n (i:I):=if P.eval (x i)=(y i).eval z then 2*m i else 2*b i
 have aA (i:I):(X-C (x i))^(n i)∣evalContact (ubu G z) P:=by
  by_cases h:P.eval (x i)=(y i).eval z
  .simp only[n,ite_eq_left h]
   exact urK.fitted (x i) (y i) z P f (decode (width q T) u)
    (multiplier (decode (localWidth q (T-H)) (v i))) (m i) (ad i) (ab ▸ onF) h
  simp only[n,ite_eq_right h]
  by_cases d:b i=0
  .simp[d]
  rcases ar i d with ⟨r,hr,dR⟩|⟨r,hr,dE⟩
  .have ac:o r=b (c r):=dR.trans (congrArg b hr).symm
   rw[<-hr,<-ac]
   exact und.uAWl F G (x (c r)) (y (c r)) z P s (o r)
    t.le Gs onF (ae r) (safe z hz r (Finset.mem_univ _)) (hr.symm ▸ h) (loc r)
  .have ac:be r=b (ex r):=dE.trans (congrArg b hr).symm
   rw[<-hr,<-ac]
   exact u9N.uATK (x (ex r)) (y (ex r)) z P f (decode (width q T) u)
    (er r) (be r) (L r) (al r) (ak r) (ab ▸ onF) (hr.symm ▸ h)
 have dG:=uy6 w W hw.le (ubu G z) P pd
  (urK.uzR w W G Gw z)
 have am:=uCMt F G g z P s extra t.le Gs onF units av
 letI:=Classical.decEq I
 have ao:=uD2P x g _ pn aq extra n aA am (dG.trans_lt load);exact uxP F G 1 s t.le Gs (by omega) z P onF ao
lemma uBXJ {w W WF s q T H J:ℕ}(hw:1< w)(hs:1<= s)(x:I↪K)(y:I-> K[X])(c:R-> I)(ex:E-> I)(k m b:I->ℕ)(n:R->ℕ)(g o:E->ℕ)(al: ∀ i,b i≠0 ->
   (∃ r:R,c r=i/\n r=b i)\/(∃ r:E,ex r=i/\g r=b i))(d:KerDIdx w WF 1-> K[X])(F:ContactPoly (Polynomial K))(aa:F=∑ e,cC (d e)*ucS e.1)(height:mixed q F<= H)(aq:Irreducible F)(p:F.natDegree=1)(ab:contactDeriv F=0)(quartic:(F.coeff 1).natDegree=4)(ac: ∀ i,twOrdGE (localized (x i) (y i) d) (k i))(t: ∀ r,k (c r)=2)(ao: ∀ r,evalXAt (F.coeff 1) (x (c r))≠0)(u:Global K w W s q T)(v:Aux K m k s 1 q T H)(f:K[X])(pn:f≠0)(ak: ∀ i,f.eval (x i)≠0)(extra:ℕ)(an:umZ (f^extra)∣resultant F (source q T u) 1 s)(aj:resultant F (source q T u) 1 s≠0)(am:(resultant F (source q T u) 1 s).natDegree<= J+4*s)(ag: ∀ i,twOrdGE (localized (x i) (y i) (decode (width q T) u)-
    localized (x i) (y i) d*multiplier (decode (localWidth q (T-H)) (v i))) (m i))(ae: ∀ r,∀ l< n r,∀ j,2*m (c r)+3*s<=2*l+j->j<= J+4*s ->
   ((ubo.phi F (x (c r)) (y (c r)) u).coeff j).coeff (2*l)=0)(L:E-> Fibre K)(ai: ∀ r,(localized (x (ex r)) (y (ex r)) d).coeff 0=
   (X:Fibre K)^(o r)*L r)(af: ∀ r,remainderConditions (localized (x (ex r)) (y (ex r)) d)
   ((X:Fibre K)^(o r)) (L r) (g r) (ug8.localSource (x (ex r)) (y (ex r)) u)):
  ∃ excluded:Finset K,excluded.card<= Fintype.card R*H /\
   (∀ j a,(((resultant F (source q T u) 1 s).coeff j).coeff a).natDegree<= T+s*H) /\
   (∀ i,OrdGE (resultant F (source q T u) 1 s) (x i) (y i) (resultantOrder (m i) (k i) s)) /\
   ∀ z∉excluded,∀ P:K[X],P.natDegree<= w->evalContact (ubu F z) P=0 ->
    IsCoprime f (((ubu F z).coeff 1).eval P) ->
    W<(∑ i,if P.eval (x i)=(y i).eval z then 2*m i else 2*b i)+extra*f.natDegree ->
    triEval (resultant F (source q T u) 1 s) z P=0:=by
 have ap:0< w:=by omega
 have ad (r:R):2*m (c r)+3*s<= resultantOrder (m (c r)) (k (c r)) s:=by
  rw[t r];simp only[resultantOrder,show (2:ℕ)≠0 by decide,ite_eq_right,ite_false,show (2*2-1:ℕ)=3 from rfl,Nat.mul_comm s 3,le_refl]
 have ah (r:R):ordinateHom (x (c r)) (y (c r)) (F.coeff 1)=
   monomial 4 (und.quartic F (x (c r))):=by
  have h:=ac (c r);rw[t r] at h
  simpa only[und.top F _ _ quartic.le] using
   u9P.form ap (x (c r)) (y (c r)) d F aa h p ab quartic.le
 exact uBXK hw hs x y c ex k m b n (fun r=> m (c r)) g o al
  d F aa height aq p ab quartic ac ad ah ao
  u v f pn ak extra an aj am ag ae L ai af
end ProximityPrize.SubmissionBinaryLower.uda
namespace ProximityPrize.SubmissionBinaryLower.ujV
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl ubi ubw ucn
open ubY ubY.ubN udk ucD
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
lemma uAVh (D:ubN)(a:D.gj 1=0):
  D.f1=C (D.gj 2)*X^4+C (D.gj 0):=by rw[D.umE,Fin.sum_univ_three];norm_num[a,add_comm]
private lemma uDLq (D:ubN)(a:D.gj 1=0)(x y:K):
  shiftBi x y D.f1=C ((D.gj 2).comp (C x+X))*X^4+
   C ((D.gj 2*(C y)^4+D.gj 0).comp (C x+X)):=by
 have t:(C (C y)+X:BiPoly K)^4=(C (C y))^4+X^4:=by
  rw[show (4:ℕ)=2*2 by decide,pow_mul,add_pow_char _ _ 2,add_pow_char _ _ 2,<-pow_mul,<-pow_mul]
 rw[uAVh D a,uwC,ukZ,shiftBi_C,uoE,shiftBi_X,t,
  shiftBi_C,mul_add]
 simp only[<-map_pow,<-map_mul,add_comp,mul_comp,C_comp];rw[map_add];ring
lemma u2U (D:ubN)(a:D.gj 1=0)(i:I):
  (X-C (BinaryIRSProfile.domain i))^(2*D.k i-1)∣D.gj 2*(C (D.y i))^4+D.gj 0:=by
 apply uum;intro n hn;have h:=(D.unm i).2 n 0 (by omega)
 change ((shiftBi (BinaryIRSProfile.domain i) (D.y i) D.f1).coeff 0).coeff n=0 at h;rw[uDLq D a] at h
 simpa only[coeff_add,coeff_C_mul_X_pow,if_neg (by decide:(0:ℕ)≠4),
  zero_add,coeff_C,ite_true] using h
lemma uCaR (D:ubN)(b:D.gj 1=0)(d:2*(D.W_F+1-5*wY)+2097152+(D.W_F+1-wY)<
   4*((Finset.univ:Finset I).filter fun i=>2<= D.k i).card):
  ∃ κ:K[X],hasseDeriv 2 Ndom=κ*Ndom.derivative/\op (D.gj 2) κ (Ndom*D.gj 0)=0:=by
 obtain ⟨κ,kd,rel⟩:=ucP.u7l;refine ⟨κ,rel,?_⟩
 apply uCcp BinaryIRSProfile.domain D.y
  ((Finset.univ:Finset I).filter fun i=>2<= D.k i) (D.gj 2) (D.gj 0) Ndom κ rel kd
 .intro i hi
  have k:=(Finset.mem_filter.mp hi).2;exact (pow_dvd_pow _ (by omega:3<=2*D.k i-1)).trans (u2U D b i)
 .intro i _
  exact ucP.ujw i
 .have a:=D.uh3 2
  have c:=D.uh3 0;have M:=ucP.udu;have e:(D.gj 2).natDegree<= D.W_F+1-5*wY:=a;have f:(D.gj 0).natDegree<= D.W_F+1-wY:=c;omega
end ProximityPrize.SubmissionBinaryLower.ujV
namespace ProximityPrize.SubmissionBinaryLower.uqc
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY N Ndom)
open ubi ubw ucn
open ubY ubY.ubN ubY.ubh
open ucP ucB ueD ujV
open ubQ (uj9 ujo)
open ucu (nativeExceptional)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 5000
local notation (priority := high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
private lemma uAST {R:Type*} [CommRing R] [CharP R 2](u v:R):
  (u+v)^4=u^4+v^4:=by
 rw[show (4:ℕ)=2*2 by decide,pow_mul,add_pow_char _ _ 2,add_pow_char _ _ 2,
  <- pow_mul,<- pow_mul]
lemma ur4 {R:Type*} [CommRing R] [CharP R 2](p:R[X]):
  (p^2).derivative=0:=by have h2:((2:ℕ):R)=0:=CharP.cast_eq_zero R 2;rw[derivative_pow,h2,map_zero,zero_mul,zero_mul]
lemma uAD3 {R:Type*} [CommRing R] [CharP R 2](p:R[X]):
  (p^4).derivative=0:=by rw[show (4:ℕ)=2*2 by decide,pow_mul];exact ur4 _
private lemma uAS2 {D:ubN}(S:ubh D):
  S.p.comp (X^2)≠0:=
 fun z=> S.hp ((uhb _).mp z)
private lemma uD2I {D:ubN}(S:ubh D)(a:D.gj 1=0):
  S.M21=0/\S.M10=0:=by
 have b:S.p.comp (X^2)≠0:=uAS2 S;obtain ⟨ab,_,bc⟩:=uuj S;rw[a,mul_zero,derivative_zero] at ab;rw[a,zero_mul,derivative_zero] at bc
 exact ⟨(uhb _).mp ((mul_eq_zero.mp ab.symm).resolve_left b),
  (uhb _).mp ((mul_eq_zero.mp bc.symm).resolve_left b)⟩
private lemma uD2J {D:ubN}(S:ubh D)(a:D.gj 1=0):
  D.Pj 1=0/\D.Bj 1=0:=by
 have b:D.Bj 1=0:=by
  have h:=ulj D 1;rw[a,derivative_zero] at h;exact (uhb _).mp h.symm
 have c:D.Pj 1=0:=by
  have h:=uk2 S 1;rw[a,zero_mul,derivative_zero] at h;exact (uhb _).mp ((mul_eq_zero.mp h.symm).resolve_left (uAS2 S))
 exact ⟨c,b⟩
lemma uoi {D:ubN}(S:ubh D)(g:D.gj 1=0)(y:K):
  let a:=D.gj 2;let C₀:=D.gj 0+a*C (y^4);let B:=(D.A0sh y 2).comp (X^2);let b:=(D.A0sh y 0).comp (X^2);let W:=(a*D.gj 0).derivative;let δ:=S.p.comp (X^2);let U:=S.M20.comp (X^2)
  W=δ*U /\
  (a*C₀).derivative=W /\
  W≠0 /\
  C₀≠0 /\
  a*b+C₀*B=(S.R+C y*δ)*U /\
  D.ResY=a*(a*b+C₀*B)^4+C₀*W^4:=by
 dsimp only
 set a:=D.gj 2
 set c:=D.gj 0
 set C₀:=c+a*C (y^4)
 set B:=(D.A0sh y 2).comp (X^2)
 set b:=(D.A0sh y 0).comp (X^2)
 set W:=(a*c).derivative
 set δ:=S.p.comp (X^2)
 set U:=S.M20.comp (X^2)
 have n:δ≠0:=uAS2 S;have d:W=δ*U:=(uuj S).2.1
 have f:(a*C₀).derivative=W:=by
  have h1:a*C₀=a*c+a^2*C (y^4):=by dsimp[C₀];ring
  have h2:(a^2*C (y^4)).derivative=0:=by
   rw[derivative_mul,ur4,derivative_C,zero_mul,mul_zero,add_zero]
  rw[h1,derivative_add,h2,add_zero]
 obtain ⟨hM21,hM10⟩:=uD2I S g
 have aa:S.Q2=S.M20^2:=by
  unfold ubh.Q2;rw[hM21,hM10,mul_zero,add_zero]
 have j:D.ResY=S.H1*U^4:=by
  rw[S.uARD,aa,pow_comp];dsimp[U];ring
 have ab:U≠0:=by
  intro z;apply D.ResY_ne_zero;rw[j,z,zero_pow (by decide),mul_zero]
 have m:W≠0:=by
  rw[d];exact mul_ne_zero n ab
 have v:C₀≠0:=by
  intro z;apply m;rw[<- f,z,mul_zero,derivative_zero]
 obtain ⟨hP1,hB1⟩:=uD2J S g
 have hB:B=(D.Pj 2).comp (X^2)+C y*a.derivative:=by
  dsimp[B,a];unfold ubN.A0sh ubN.Bsh;simp only[Fin.val_two,add_comp,mul_comp,C_comp,<- ulj D 2]
 have i:C₀.derivative=c.derivative+C (y^4)*a.derivative:=by
  dsimp[C₀];rw[derivative_add,derivative_mul,derivative_C,mul_zero,add_zero];ring
 have hL:b=(D.Pj 0).comp (X^2)+C (y^4)*(D.Pj 2).comp (X^2) +
   C y*C₀.derivative:=by
  dsimp[b];rw[i];unfold ubN.A0sh ubN.Bsh
  simp only[Fin.val_zero,hP1,hB1,mul_zero,add_zero,add_comp,mul_comp,C_comp,
   <- ulj D 0,<- ulj D 2]
  dsimp[a,c]
 have k:a*b+C₀*B=(S.R+C y*δ)*U:=by
  apply mul_left_cancel₀ n
  have x:δ*(D.Pj 0).comp (X^2)=c.derivative*S.R+c*S.R.derivative:=by
   have h:=uk2 S 0;rw[derivative_mul] at h;exact h.symm
  have l:δ*(D.Pj 2).comp (X^2)=a.derivative*S.R+a*S.R.derivative:=by
   have h:=uk2 S 2;rw[derivative_mul] at h;exact h.symm
  have o:δ*U=a.derivative*C₀+a*C₀.derivative:=by
   rw[<- d,<- f,derivative_mul]
  have t:δ*b=C₀.derivative*S.R+C₀*S.R.derivative+C y*δ*C₀.derivative:=by
   rw[hL]
   have e:δ*((D.Pj 0).comp (X^2)+C (y^4)*(D.Pj 2).comp (X^2) +
     C y*C₀.derivative) =
     (δ*(D.Pj 0).comp (X^2))+C (y^4)*(δ*(D.Pj 2).comp (X^2)) +
     C y*δ*C₀.derivative:=by ring
   rw[e,x,l,i];dsimp[C₀];ring
  have s:δ*B=a.derivative*S.R+a*S.R.derivative+C y*δ*a.derivative:=by
   rw[hB]
   have e:δ*((D.Pj 2).comp (X^2)+C y*a.derivative) =
     (δ*(D.Pj 2).comp (X^2))+C y*δ*a.derivative:=by ring
   rw[e,l]
  have q:δ*(a*b+C₀*B)=a*(δ*b)+C₀*(δ*B):=by ring
  have r:δ*((S.R+C y*δ)*U)=(S.R+C y*δ)*(δ*U):=by ring
  rw[q,r,t,s,o];have h2:(2:K[X])=0:=CharP.cast_eq_zero _ 2;linear_combination h2*(a*C₀*S.R.derivative)
 have w:S.H1=a*(S.R+C y*δ)^4+C₀*δ^4:=by
  unfold ubh.H1;rw[g,mul_zero,add_zero,uAST,mul_pow,<- map_pow];dsimp[C₀,δ,a,c];have h2:(2:K[X])=0:=CharP.cast_eq_zero _ 2;linear_combination -h2*(a*C (y^4)*δ^4)
 have hRes:D.ResY=a*(a*b+C₀*B)^4+C₀*W^4:=by
  rw[j,w,k,d];ring
 exact ⟨d,f,m,v,k,hRes⟩
lemma u9L {D:ubN}(S:ubh D)(n:D.gj 1=0)(R T:E)(g:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2) =
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4):
  ∃ (μ:K)(d r:K[X]),μ≠0/\d≠0/\r≠0 /\
   (D.gj 2*D.gj 0).derivative*d^4=C μ*(D.gj 2)^2*Ndom^2*r^4 /\
   ∀ y:K,∃ d₀ v:K[X],d₀≠0 /\
    C μ*(D.gj 2*(D.gj 0+D.gj 2*C (y^4))*d₀^4) =
     (D.gj 2*D.gj 0).derivative*Ndom*d₀^4+C μ*((D.gj 2)^2*v^4):=by
 set a:=D.gj 2
 set c:=D.gj 0
 set δ:=S.p.comp (X^2)
 set M:=Ndom
 set W:=(a*c).derivative
 have ad:W≠0:=(uoi S n 0).2.2.1;have l:δ≠0:=uAS2 S;have an:a≠0:=D.ucc;obtain ⟨rN,rD,hrD,hR⟩:=IsFractionRing.div_surjective (A:=K[X]) R;obtain ⟨tN,tD,htD,hT⟩:=IsFractionRing.div_surjective (A:=K[X]) T;have i:rD≠0:=nonZeroDivisors.ne_zero hrD;have j:tD≠0:=nonZeroDivisors.ne_zero htD
 set d:=rD*tD
 set r':=rN*tD
 set t':=tN*rD
 have e:d≠0:=mul_ne_zero i j;have m:Function.Injective planeMap:=IsFractionRing.injective K[X] E
 have b (p:K[X]) (hp:p≠0):planeMap p≠0:=
  fun h=> hp (m (h.trans (map_zero planeMap).symm))
 have ab:R=planeMap r'/planeMap d:=by
  rw[<- hR];dsimp[r',d];rw[map_mul,map_mul];have h1:=b rD i;have h2:=b tD j;field_simp
 have ac:T=planeMap t'/planeMap d:=by
  rw[<- hT];dsimp[t',d];rw[map_mul,map_mul];have h1:=b rD i;have h2:=b tD j;field_simp
 have t:(D.f1.map planeMap).eval (planeValue S) =
   planeMap a*(planeMap S.R/planeMap δ)^4+planeMap c:=by
  rw[(unF S).1]
  simp only[quartic,eval_add,eval_mul,eval_C,eval_pow,eval_X,n,map_zero,zero_mul,
   add_zero]
  rfl
 rw[t,ab,ac] at g
 have q:planeMap (a*c*(δ*d)^4+a^2*(S.R*d)^4) =
   planeMap (a^2*M^3*(r'*δ)^4+a^2*M^4*(t'*δ)^4):=by
  have ag:=b a an;have ae:=b d e;have af:=b δ l;simp only[map_add,map_mul,map_pow];field_simp at g;linear_combination planeMap a*g
 have hClear:a*c*(δ*d)^4+a^2*(S.R*d)^4 =
   a^2*M^3*(r'*δ)^4+a^2*M^4*(t'*δ)^4:=
  m q
 have f:=congrArg Polynomial.derivative hClear
 have aa:(M^3).derivative=M^2*M.derivative:=by
  rw[show M^3=M^2*M by ring,derivative_mul,ur4 M,zero_mul,zero_add]
 simp only[derivative_add,derivative_mul,uAD3,ur4,
  aa,mul_zero,zero_mul,add_zero,zero_add] at f
 obtain ⟨hMd,hμn,_⟩:=ucP.ue4;rw[hMd] at f;have w:W=a.derivative*c+a*c.derivative:=derivative_mul
 have s:δ^4*(W*d^4)=δ^4*(C (Ndom.coeff 1)*a^2*M^2*r'^4):=by
  rw[w];linear_combination f
 have k:W*d^4=C (Ndom.coeff 1)*a^2*M^2*r'^4:=
  mul_left_cancel₀ (pow_ne_zero 4 l) s
 have x:r'≠0:=by
  intro z;have h0:W*d^4=0:=by rw[k,z,zero_pow (by decide),mul_zero]
  exact mul_ne_zero ad (pow_ne_zero 4 e) h0
 refine ⟨Ndom.coeff 1,d,r',hμn,e,x,k,?_⟩;intro y;refine ⟨δ*d,S.R*d+M*(t'*δ)+C y*(δ*d),mul_ne_zero l e,?_⟩;have o:=eq_sub_of_add_eq hClear;rw[CharTwo.sub_eq_add] at o
 change C (Ndom.coeff 1)*(a*(c+a*C (y^4))*(δ*d)^4) =
   W*M*(δ*d)^4+_
 rw[mul_add a c,add_mul,o,uAST,uAST,map_pow];linear_combination -(M*δ^4)*k
lemma uD2L {D:ubN}(S:ubh D)(b:D.gj 1=0)(R T:E)(a:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2) =
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4):
  ∃ (μ:K)(d r:K[X]),μ≠0/\d≠0/\r≠0 /\
   (D.gj 2*D.gj 0).derivative*d^4=C μ*(D.gj 2)^2*Ndom^2*r^4:=by obtain ⟨μ,d,r,hμ,hd,hr,h,_⟩:=u9L S b R T a;exact ⟨μ,d,r,hμ,hd,hr,h⟩
section PolyHelpers
variable {F:Type*} [Field F]
lemma uiK (p:F[X])(a:p≠0)(x:F)(n:ℕ):
  (p^n).rootMultiplicity x=n*p.rootMultiplicity x:=by
 induction n with
 | zero=> simp
 | succ n ih=>
  rw[pow_succ,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero n a) a),ih,
   Nat.succ_mul]
lemma uBE3 (p:F[X])(x:F)(d:p.derivative≠0):
  p.rootMultiplicity x-1<=p.derivative.rootMultiplicity x:=by
 set k:=p.rootMultiplicity x with hk
 by_cases h0:k=0
 .omega
 .have b:(X-C x)^k∣p:=hk ▸ pow_rootMultiplicity_dvd p x
  rcases b with ⟨q,hq⟩
  have c:(X-C x)^k=(X-C x)^(k-1)*(X-C x):=by
   conv_lhs=> rw[<- Nat.sub_add_cancel (Nat.pos_of_ne_zero h0),pow_succ]
  have a:(X-C x)^(k-1)∣p.derivative:=by
   rw[hq,derivative_mul,derivative_pow];refine dvd_add ?_ ?_
   .refine ⟨C (k:F)*(X-C x).derivative*q,?_⟩
    ring
   .rw[c]
    exact ⟨(X-C x)*q.derivative,by ring⟩
  exact (Polynomial.le_rootMultiplicity_iff d).mpr a
lemma uAlQ (p:F[X])(x:F)(f:p≠0)(h1:p.rootMultiplicity x=1):
  p.derivative.rootMultiplicity x=0:=by
 have a:(X-C x)^1∣p:=h1 ▸ pow_rootMultiplicity_dvd p x;rw[pow_one] at a;rcases a with ⟨q,hq⟩
 have d:q.eval x≠0:=by
  intro e;have b:X-C x∣q:=dvd_iff_isRoot.mpr e
  have h2:(X-C x)^2∣p:=by
   rw[hq,sq];exact mul_dvd_mul_left _ b
  have g:=(Polynomial.le_rootMultiplicity_iff f).mpr h2;omega
 have c:p.derivative.eval x≠0:=by
  rw[hq,derivative_mul,derivative_sub,derivative_X,derivative_C,sub_zero,one_mul,
   eval_add,eval_mul,eval_sub,eval_X,eval_C,sub_self,zero_mul,add_zero]
  exact d
 exact Polynomial.rootMultiplicity_eq_zero c
lemma u08 (u:F)(a:u≠0)(x:F):
  (C u).rootMultiplicity x=0:=
 Polynomial.rootMultiplicity_eq_zero (by simpa using a)
private lemma uDIB [CharP F 2](p:F[X])(x:F)(c:p≠0)(b:p.IsRoot x)(a:p.derivative.eval x≠0):
  p.rootMultiplicity x=1:=by
 have d:1<=p.rootMultiplicity x:=(rootMultiplicity_pos c).mpr b
 have e:p.rootMultiplicity x<=1:=by
  by_contra hgt
  have h2:(X-C x)^2∣p:=
   (pow_dvd_pow _ (by omega:2<=p.rootMultiplicity x)).trans (pow_rootMultiplicity_dvd p x)
  rcases h2 with ⟨q,hq⟩;apply a
  rw[hq,derivative_mul,ur4,zero_mul,zero_add,
   eval_mul,eval_pow,eval_sub,eval_X,eval_C,sub_self,zero_pow (by decide),zero_mul]
 omega
end PolyHelpers
lemma Ndom_ne_zero:Ndom≠0:=by
 obtain ⟨hMd,hμn,_⟩:=ucP.ue4;intro z;have a:Ndom.derivative=0:=by rw[z,derivative_zero]
 exact hμn (C_eq_zero.mp (hMd.symm.trans a))
lemma uup (i:I):
  (Ndom.map ι).rootMultiplicity (ι (BinaryIRSProfile.domain i))=1:=by
 have c:Ndom.map ι≠0:=(Polynomial.map_ne_zero_iff ι.injective).mpr Ndom_ne_zero
 have b:(Ndom.map ι).IsRoot (ι (BinaryIRSProfile.domain i)):=by
  rw[IsRoot,eval_map_apply,ucP.ujw i,map_zero]
 have a:(Ndom.map ι).derivative.eval (ι (BinaryIRSProfile.domain i))≠0:=by
  obtain ⟨hMd,hμn,_⟩:=ucP.ue4;rw[derivative_map,hMd,Polynomial.map_C,eval_C];exact fun z=> hμn (ι.injective (z.trans (map_zero ι).symm))
 exact uDIB (Ndom.map ι) _ c b a
lemma u5P (x:L)(a: ∀ i:I,ι (BinaryIRSProfile.domain i)≠x):
  (Ndom.map ι).rootMultiplicity x=0:=
 Polynomial.rootMultiplicity_eq_zero (ucP.u0m x a)
lemma u8D {p:K[X]} {a:K} {n:ℕ}(c:(X-C (a^2))^n∣p):
  (X-C (ι a))^(2*n)∣(p.comp (X^2)).map ι:=by
 rcases c with ⟨q,hq⟩
 have b:p.comp (X^2)=(X-C a)^(2*n)*q.comp (X^2):=by
  rw[hq,mul_comp,pow_comp,sub_comp,X_comp,C_comp]
  have d:X^2-C (a^2)=(X-C a)^2:=by
   rw[CharTwo.sub_eq_add,CharTwo.sub_eq_add,add_pow_char _ _ 2,map_pow]
  rw[d,<- pow_mul]
 rw[b,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_sub,Polynomial.map_X,
  Polynomial.map_C]
 exact dvd_mul_right _ _
lemma uBQa (D:ubN)(c:D.gj 1=0)(i:I)(d:D.k i=3):
  (D.gj 2).eval (BinaryIRSProfile.domain i)=0:=by
 set x:=BinaryIRSProfile.domain i
 set y:=D.y i
 have a:=(D.unm i).2 0 4 (by omega)
 change ((shiftBi x y D.f1).coeff 4).coeff 0=0 at a
 have b:shiftBi x y D.f1 =
   C ((D.gj 2).comp (C x+X))*X^4 +
   C ((D.gj 2*(C y)^4+D.gj 0).comp (C x+X)):=by
  have t:(C (C y)+X:BiPoly K)^4=(C (C y))^4+X^4:=uAST _ _
  rw[uAVh D c,uwC,ukZ,shiftBi_C,uoE,
   shiftBi_X,t,shiftBi_C,mul_add]
  simp only[<- map_pow,<- map_mul,add_comp,mul_comp,C_comp];rw[map_add];ring
 rw[b,coeff_add,coeff_C_mul_X_pow,ite_eq_left rfl,coeff_C,
  ite_eq_right (by decide:(4:ℕ)≠0),add_zero] at a
 simpa [Polynomial.coeff_zero_eq_eval_zero,eval_comp] using a
lemma uAnh (D:ubN)(c:D.gj 1=0)(i:I)(b:D.f1.map (evalRingHom (BinaryIRSProfile.domain i))=0):
  (D.gj 2).eval (BinaryIRSProfile.domain i)=0:=by have a:=congrArg (fun p:K[X]=> p.coeff 4) b;rw[uAVh D c] at a;simpa [coeff_add,coeff_C_mul_X_pow,coeff_C] using a
private lemma uCcu {F:Type*} [Field F](d a C₀ c B W:F[X])(x:F)(ℓ b:ℕ)(h:d≠0)(k:d=a*(a*c+C₀*B)^4+C₀*W^4)(v:(X-C x)^ℓ∣c)(s:(X-C x)^b∣B):
  min (5*a.rootMultiplicity x+4*ℓ)
   (min (a.rootMultiplicity x+4*C₀.rootMultiplicity x+4*b)
      (C₀.rootMultiplicity x+4*W.rootMultiplicity x)) <=
   d.rootMultiplicity x:=by
 set A₀:=a.rootMultiplicity x
 set C₀m:=C₀.rootMultiplicity x
 set m:=W.rootMultiplicity x
 have f:(X-C x)^A₀∣a:=pow_rootMultiplicity_dvd a x;have e:(X-C x)^C₀m∣C₀:=pow_rootMultiplicity_dvd C₀ x;have p:(X-C x)^m∣W:=pow_rootMultiplicity_dvd W x;have n:(X-C x)^(A₀+ℓ)∣a*c:=by rw[pow_add];exact mul_dvd_mul f v
 have o:(X-C x)^(C₀m+b)∣C₀*B:=by rw[pow_add];exact mul_dvd_mul e s
 set t:=min (A₀+ℓ) (C₀m+b)
 have l:(X-C x)^t∣a*c+C₀*B:=
  dvd_add ((pow_dvd_pow _ (min_le_left _ _)).trans n)
   ((pow_dvd_pow _ (min_le_right _ _)).trans o)
 have i:(X-C x)^(A₀+4*t)∣a*(a*c+C₀*B)^4:=by
  rw[pow_add,mul_comm 4 t,pow_mul];exact mul_dvd_mul f (pow_dvd_pow_of_dvd l 4)
 have j:(X-C x)^(C₀m+4*m)∣C₀*W^4:=by
  rw[pow_add,mul_comm 4 m,pow_mul];exact mul_dvd_mul e (pow_dvd_pow_of_dvd p 4)
 set bound:=min (5*A₀+4*ℓ) (min (A₀+4*C₀m+4*b) (C₀m+4*m))
 have q:bound<=A₀+4*t:=by dsimp[bound,t];omega
 have r:bound<=C₀m+4*m:=by dsimp[bound];omega
 have g:(X-C x)^bound∣d:=by
  rw[k];exact dvd_add ((pow_dvd_pow _ q).trans i) ((pow_dvd_pow _ r).trans j)
 exact (Polynomial.le_rootMultiplicity_iff h).mpr g
lemma uABS {D:ubN}(S:ubh D)(d:D.gj 1=0)(y:K)(x:L)(ℓ b:ℕ)(g:(X-C x)^ℓ∣((D.A0sh y 0).comp (X^2)).map ι)(f:(X-C x)^b∣((D.A0sh y 2).comp (X^2)).map ι):
  min (5*((D.gj 2).map ι).rootMultiplicity x+4*ℓ)
   (min (((D.gj 2).map ι).rootMultiplicity x +
      4*((D.gj 0+D.gj 2*C (y^4)).map ι).rootMultiplicity x+4*b)
      (((D.gj 0+D.gj 2*C (y^4)).map ι).rootMultiplicity x +
      4*((D.gj 2*D.gj 0).derivative.map ι).rootMultiplicity x)) <=
   (D.ResY.map ι).rootMultiplicity x:=by
 have c:=(uoi S d y).2.2.2.2.2
 have a:D.ResY.map ι =
   ((D.gj 2).map ι) *
    (((D.gj 2).map ι)*(((D.A0sh y 0).comp (X^2)).map ι) +
     ((D.gj 0+D.gj 2*C (y^4)).map ι)*(((D.A0sh y 2).comp (X^2)).map ι))^4 +
   ((D.gj 0+D.gj 2*C (y^4)).map ι)*((D.gj 2*D.gj 0).derivative.map ι)^4:=by
  have e:=congrArg (Polynomial.map ι) c;simpa only[Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow] using e
 exact uCcu (D.ResY.map ι) ((D.gj 2).map ι)
  ((D.gj 0+D.gj 2*C (y^4)).map ι) (((D.A0sh y 0).comp (X^2)).map ι)
  (((D.A0sh y 2).comp (X^2)).map ι) ((D.gj 2*D.gj 0).derivative.map ι) x ℓ b
  ((Polynomial.map_ne_zero_iff ι.injective).mpr D.ResY_ne_zero) a g f
lemma uApF (a C₀ m:ℕ)(e:a+C₀-1<=m)(f:m % 4=(2*a) % 4)(h1:a+C₀=1→m=0):
  a<=min (5*a) (min (a+4*C₀) (C₀+4*m)):=by by_cases d:a=0;{subst d;omega};{by_cases b:a=1;{subst b;by_cases c:C₀=0;{subst c;have:=h1 rfl;omega};{omega}};{omega}}
lemma uApA (a C₀ m:ℕ)(b:a+C₀-1<=m):
  a<=min (5*a) (min (a+4*C₀) (C₀+4*m))+1:=by
 omega
lemma uApB (a C₀ m:ℕ)(f:1<=C₀)(d:a+C₀-1<=m)(e:m % 4=(2*a+2) % 4)(h1:a+C₀=1→m=0):
  a+4<=min (5*a+8) (min (a+4*C₀) (C₀+4*m)):=by by_cases c:a=0;{subst c;by_cases b:C₀=1;{subst b;have:=h1 rfl;omega};{omega}};{omega}
lemma uApC (a C₀ m:ℕ)(d:3<=C₀)(b:a+C₀-1<=m)(c:m % 4=(2*a+2) % 4):
  a+11<=min (5*a+16) (min (a+4*C₀) (C₀+4*m)):=by
 omega
lemma uApD (a C₀ m:ℕ)(d:1<=a)(e:3<=C₀)(b:a+C₀-1<=m)(c:m % 4=(2*a+2) % 4):
  a+12<=min (5*a+16) (min (a+4*C₀) (C₀+4*m)):=by
 omega
lemma uApE (a C₀ m:ℕ)(d:1<=a)(e:5<=C₀)(b:a+C₀-1<=m)(c:m % 4=(2*a+2) % 4):
  a+27<=min (5*a+24) (min (a+4*C₀+8) (C₀+4*m)):=by
 omega
lemma uAYB {D:ubN}(S:ubh D)(c:D.gj 1=0)(cap: ∀ i,D.k i<=3)(R T:E)(aq:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2) =
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)(B:Finset L)(ab: ∀ x∈B,(∀ i:I,ι (BinaryIRSProfile.domain i)≠x) /\
   ((D.gj 2).map ι).eval x=0/\((D.gj 0).map ι).eval x=0):
  2097176+16*D.n3+nativeExceptional D+4*B.card <=
   8*(D.W_F-5242874)+12*D.n0+7*D.n1:=by
 obtain ⟨μ,d,r,hμn,hdn,hrn,hWform⟩:=uD2L S c R T aq;have aj:(D.gj 2*D.gj 0).derivative≠0:=(uoi S c 0).2.2.1
 have a: ∀ p:K[X],p≠0→p.map ι≠0:=
  fun p hp=> (Polynomial.map_ne_zero_iff ι.injective).mpr hp
 have ac: ∀ x:L,
   ((D.gj 2*D.gj 0).derivative.map ι).rootMultiplicity x % 4 =
    (2*((D.gj 2).map ι).rootMultiplicity x+2*(Ndom.map ι).rootMultiplicity x) % 4:=by
  intro x;have hM:=congrArg (Polynomial.map ι) hWform;simp only[Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C] at hM;have aM:=congrArg (fun p:L[X]=> p.rootMultiplicity x) hM
  have aC:(D.gj 2*D.gj 0).derivative.map ι≠0:=a _ aj;have aG:(d.map ι)^4≠0:=pow_ne_zero 4 (a d hdn);have ah:ι μ≠0:=fun z=> hμn (ι.injective (z.trans (map_zero ι).symm))
  have t:C (ι μ)≠0:=C_ne_zero.mpr ah;have s:((D.gj 2).map ι)^2≠0:=pow_ne_zero 2 (a _ D.ucc);have af:(Ndom.map ι)^2≠0:=pow_ne_zero 2 (a Ndom Ndom_ne_zero);have aH:(r.map ι)^4≠0:=pow_ne_zero 4 (a r hrn)
  rw[rootMultiplicity_mul (mul_ne_zero aC aG),
   rootMultiplicity_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero t s) af) aH),
   rootMultiplicity_mul (mul_ne_zero (mul_ne_zero t s) af),
   rootMultiplicity_mul (mul_ne_zero t s),
   uiK _ (a d hdn),
   uiK _ (a _ D.ucc),
   uiK _ (a Ndom Ndom_ne_zero),
   uiK _ (a r hrn),
   u08 _ ah,zero_add] at aM
  omega
 have aa: ∀ (y:K) (x:L),
   ((D.gj 2).map ι).rootMultiplicity x +
    ((D.gj 0+D.gj 2*C (y^4)).map ι).rootMultiplicity x-1 <=
    ((D.gj 2*D.gj 0).derivative.map ι).rootMultiplicity x /\
   (((D.gj 2).map ι).rootMultiplicity x +
    ((D.gj 0+D.gj 2*C (y^4)).map ι).rootMultiplicity x=1 ->
    ((D.gj 2*D.gj 0).derivative.map ι).rootMultiplicity x=0):=by
  intro y x;have aI:=(uoi S c y).2.1;have ai:=(uoi S c y).2.2.2.1
  have aD:(D.gj 2*(D.gj 0+D.gj 2*C (y^4))).map ι≠0:=
   a _ (mul_ne_zero D.ucc ai)
  have ae:((D.gj 2*(D.gj 0+D.gj 2*C (y^4))).map ι).rootMultiplicity x =
    ((D.gj 2).map ι).rootMultiplicity x+((D.gj 0+D.gj 2*C (y^4)).map ι).rootMultiplicity x:=by
   rw[Polynomial.map_mul,
    rootMultiplicity_mul (mul_ne_zero (a _ D.ucc) (a _ ai))]
  have w:((D.gj 2*(D.gj 0+D.gj 2*C (y^4))).map ι).derivative =
    (D.gj 2*D.gj 0).derivative.map ι:=by
   rw[derivative_map,aI]
  refine ⟨?_,?_⟩
  .rw[<- ae,<- w]
   exact uBE3 _ x (w.symm ▸ a _ aj)
  .intro h1
   rw[<- w];exact uAlQ _ x aD (ae.trans h1)
 let b:I ↪ L:=⟨fun i=> ι (BinaryIRSProfile.domain i),
  fun _ _ e=> BinaryIRSProfile.domain.injective (ι.injective e)⟩
 let l:Finset L:=(Finset.univ:Finset I).map b;let ext:Finset L:=((D.gj 2).map ι).roots.toFinset \ l;let U:Finset L:=l ∪ ext;have ad:Disjoint l ext:=Finset.disjoint_sdiff
 have an:((D.gj 2).map ι).roots.toFinset ⊆ U:=by
  intro x hx
  by_cases h:x∈l
  .exact Finset.mem_union_left _ h
  .exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx,h⟩)
 have aN:B ⊆ ext:=by
  intro x hx;obtain ⟨away,ax,_⟩:=ab x hx
  refine Finset.mem_sdiff.mpr ⟨Multiset.mem_toFinset.mpr
   ((mem_roots (a _ D.ucc)).mpr ax),?_⟩
  intro aK;obtain ⟨i,_,eq⟩:=Finset.mem_map.mp aK;exact away i eq
 have aB: ∀ x∈ext,((D.gj 2).map ι).rootMultiplicity x+(if x∈B then 4 else 0) <=
   (D.ResY.map ι).rootMultiplicity x:=by
  intro x hx
  have au: ∀ i:I,ι (BinaryIRSProfile.domain i)≠x:=by
   intro i hi;exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,hi⟩)
  have j:=ac x;rw[u5P x au,mul_zero,add_zero] at j;obtain ⟨hm_ge,h1⟩:=aa 0 x;have m:=uABS S c 0 x 0 0 (by simp) (by simp)
  by_cases hb:x∈B
  .rw[if_pos hb]
   obtain ⟨_,ax,cx⟩:=ab x hb;have aQ:=(rootMultiplicity_pos (a _ D.ucc)).mpr ax
   have cp:0<((D.gj 0+D.gj 2*C ((0:K)^4)).map ι).rootMultiplicity x:=by
    apply (rootMultiplicity_pos (a _ (uoi S c 0).2.2.2.1)).mpr;simpa [Polynomial.IsRoot] using cx
   omega
  .rw[if_neg hb,add_zero]
   exact (uApF _ _ _ hm_ge j h1).trans (by simpa using m)
 let exc (i:I):Prop:=
  D.k i=2/\D.f1.map (evalRingHom (BinaryIRSProfile.domain i))=0
 let f (i:I):ℕ:=
  if D.k i=0 then 0
  else if D.k i=1 then 4
  else if D.k i=2 then (if exc i then 12 else 11)
  else 27
 let g (i:I):ℕ:=if D.k i=0 then 1 else 0
 have aw: ∀ i:I,
   ((D.gj 2).map ι).rootMultiplicity (b i)+f i <=
    (D.ResY.map ι).rootMultiplicity (b i)+g i:=by
  intro i;have j:=ac (b i)
  change ((D.gj 2*D.gj 0).derivative.map ι).rootMultiplicity (b i) % 4 =
    (2*((D.gj 2).map ι).rootMultiplicity (b i) +
     2*(Ndom.map ι).rootMultiplicity (ι (BinaryIRSProfile.domain i))) % 4 at j
  rw[uup i,mul_one] at j;obtain ⟨hm_ge,h1⟩:=aa (D.y i) (b i);have n:b i=ι (BinaryIRSProfile.domain i):=rfl
  have hL:(X-C (b i))^(2*D.k i)∣((D.A0sh (D.y i) 0).comp (X^2)).map ι:=by
   rw[n]
   simpa only[Fin.val_zero,Nat.sub_zero] using
    u8D (D.upQ i 0).1
  have hB:(X-C (b i))^(2*(D.k i-2))∣((D.A0sh (D.y i) 2).comp (X^2)).map ι:=
   u8D (D.upQ i 2).1
  have m:=uABS S c (D.y i) (b i) (2*D.k i) (2*(D.k i-2)) hL hB
  have am:(X-C (b i))^(2*D.k i-1)∣(D.gj 0+D.gj 2*C ((D.y i)^4)).map ι:=by
   have ag:=u2U D c i
   have aJ:D.gj 2*C (D.y i)^4+D.gj 0=D.gj 0+D.gj 2*C ((D.y i)^4):=by
    rw[<- map_pow];ring
   rw[aJ] at ag;have hm:=_root_.map_dvd (Polynomial.mapRingHom ι) ag;rw[n]
   simpa only[Polynomial.coe_mapRingHom,Polynomial.map_pow,
    Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C] using hm
  have aA:(D.gj 0+D.gj 2*C ((D.y i)^4)).map ι≠0:=
   a _ (uoi S c (D.y i)).2.2.2.1
  have q:2*D.k i-1<=((D.gj 0+D.gj 2*C ((D.y i)^4)).map ι).rootMultiplicity (b i):=
   (Polynomial.le_rootMultiplicity_iff aA).mpr am
  have aF:=cap i;have ap:D.k i=0\/D.k i=1\/D.k i=2\/D.k i=3:=by omega
  rcases ap with hk | hk | hk | hk
  .simp only[f,g,hk,↓reduceIte,add_zero]
   have ha:=uApA _ _ _ hm_ge;rw[hk] at m;omega
  .simp only[f,g,hk,show (1:ℕ)≠0 by decide,↓reduceIte,add_zero]
   rw[hk] at m q;have ha:=uApB _ _ _ (by omega) hm_ge j h1
   omega
  .simp only[f,g,hk,show (2:ℕ)≠0 by decide,show (2:ℕ)≠1 by decide,
    ↓reduceIte,add_zero]
   rw[hk] at m q
   by_cases he:exc i
   .simp only[he,↓reduceIte]
    have v:((D.gj 2).map ι).IsRoot (b i):=by
     rw[IsRoot,n,eval_map_apply,uAnh D c i he.2,map_zero]
    have o:1<=((D.gj 2).map ι).rootMultiplicity (b i):=
     (rootMultiplicity_pos (a _ D.ucc)).mpr v
    have ha:=uApD _ _ _ o (by omega) hm_ge j
    omega
   .simp only[he,↓reduceIte]
    have ha:=uApC _ _ _ (by omega) hm_ge j
    omega
  .simp only[f,g,hk,show (3:ℕ)≠0 by decide,show (3:ℕ)≠1 by decide,
    show (3:ℕ)≠2 by decide,↓reduceIte,add_zero]
   rw[hk] at m q
   have v:((D.gj 2).map ι).IsRoot (b i):=by
    rw[IsRoot,n,eval_map_apply,uBQa D c i hk,map_zero]
   have o:1<=((D.gj 2).map ι).rootMultiplicity (b i):=
    (rootMultiplicity_pos (a _ D.ucc)).mpr v
   have ha:=uApE _ _ _ o (by omega) hm_ge j
   omega
 have aO:
   (∑ x∈l,((D.gj 2).map ι).rootMultiplicity x)+(∑ i:I,f i) <=
    (∑ x∈l,(D.ResY.map ι).rootMultiplicity x)+(∑ i:I,g i):=by
  simp only[l,Finset.sum_map,<- Finset.sum_add_distrib];exact Finset.sum_le_sum (fun i _=> aw i)
 have ak:=Finset.sum_le_sum aB
 rw[Finset.sum_add_distrib,<- Finset.sum_filter,
   show ext.filter (fun x=> x∈B)=B from
    Finset.ext (fun x=> by simp only[Finset.mem_filter];exact ⟨And.right,fun h=> ⟨aN h,h⟩⟩),
   Finset.sum_const,smul_eq_mul] at ak
 have az:
   (∑ x∈U,((D.gj 2).map ι).rootMultiplicity x)+(∑ i:I,f i)+4*B.card <=
    (∑ x∈U,(D.ResY.map ι).rootMultiplicity x)+(∑ i:I,g i):=by
  rw[Finset.sum_union ad,Finset.sum_union ad];omega
 have ar:(∑ x∈U,((D.gj 2).map ι).rootMultiplicity x)=(D.gj 2).natDegree:=by
  rw[ujo _ _ an,natDegree_map_eq_of_injective ι.injective]
 have aP:(∑ x∈U,(D.ResY.map ι).rootMultiplicity x)<=D.ResY.natDegree:=by
  have h:=uj9 (D.ResY.map ι) U;rwa[natDegree_map_eq_of_injective ι.injective] at h
 have al:=D.uAGZ
 have av:(∑ i:I,g i)=D.n0:=by
  unfold g ubN.n0;rw[Finset.sum_ite,Finset.sum_const_zero,add_zero,Finset.sum_const,smul_eq_mul,mul_one]
 have ao:(∑ i:I,f i) =
   4*D.n1+11*D.n2+nativeExceptional D+27*D.n3:=by
  have aL: ∀ i∈(Finset.univ:Finset I),f i =
    (if D.k i=1 then 4 else 0)+(if D.k i=2 then 11 else 0) +
    (if exc i then 1 else 0)+(if 3<=D.k i then 27 else 0):=by
   intro i _;have aF:=cap i;dsimp only[f,exc]
   by_cases h0:D.k i=0
   .simp[h0]
   .by_cases h1:D.k i=1
    .simp[h1]
    .by_cases h2:D.k i=2
     .by_cases hf:D.f1.map (evalRingHom (BinaryIRSProfile.domain i))=0
      .simp[h2,hf]
      .simp[h2,hf]
     .have h3:D.k i=3:=by omega
      simp[h3]
  rw[Finset.sum_congr rfl aL]
  simp only[Finset.sum_add_distrib,Finset.sum_ite,Finset.sum_const_zero,add_zero,
   Finset.sum_const,smul_eq_mul,mul_one]
  unfold ubN.n1 ubN.n2 ubN.n3 nativeExceptional;dsimp only[exc];ring
 have ay:=D.n_sum_eq_N;have aE:=D.hWF_lo;change D.n0+D.n1+D.n2+D.n3=2097152 at ay;change 5*1048575<=D.W_F+1 at aE;change D.ResY.natDegree<=8*D.W_F-20*1048575+4+(D.gj 2).natDegree at al;rw[ar,av,ao] at az;omega
lemma uD2K {D:ubN}(S:ubh D)(b:D.gj 1=0)(cap: ∀ i,D.k i<=3)(R T:E)(a:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2) =
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4):
  2097176+16*D.n3+nativeExceptional D <=
   8*(D.W_F-5242874)+12*D.n0+7*D.n1:=by
 simpa using uAYB S b cap R T a ∅ (by simp)
end ProximityPrize.SubmissionBinaryLower.uqc
namespace ProximityPrize.SubmissionBinaryLower.udj
open Polynomial ubi ubw ucq
open uck ucz ucK udC
open ucV BCHKSSubstitutionVanish
open udH uda
open scoped BigOperators Classical
set_option maxHeartbeats 1950000
set_option maxRecDepth 5500
variable {K:Type} [Field K] [CharP K 2] {I R:Type*} [Fintype I] [DecidableEq I] [Fintype R]
private lemma uBiH {J:Type*} [Fintype J] [DecidableEq J](base extra boost A W:ℕ)(k:0< base)(l:0< A)(R T Az:Finset J)(m b:J->ℕ)(j: ∀ i,m i=base+(if i∈R then extra else 0)+(if i∈T then boost else 0))(g: ∀ i,b i=if i∈R then extra else 0)(e:W<=2*(base*A+extra*R.card+boost*T.card)-1)(f:A<= Az.card)(d:T⊆Az):
  W<∑ i,if i∈Az then 2*m i else 2*b i:=by
 have h (i:J):(if i∈Az then 2*m i else 2*b i) =
   ((if i∈Az then 2*base else 0)+(if i∈R then 2*extra else 0)+
    (if i∈T then 2*boost else 0)):=by
  by_cases a:i∈Az
  .simp only[ite_eq_left a,j]
   split_ifs<;>ring
  .have c:i∉T:=fun h=> a (d h)
   simp only[ite_eq_right a,ite_eq_right c,g,add_zero,zero_add]
   split_ifs<;>rfl
 simp only[h,Finset.sum_add_distrib,<-Finset.sum_filter,Finset.filter_mem_eq_inter,
  Finset.univ_inter,Finset.sum_const,nsmul_eq_mul,Nat.cast_id]
 calc
  W<=2*(base*A+extra*R.card+boost*T.card)-1:=e
  _<2*(base*A+extra*R.card+boost*T.card):=by
   apply Nat.sub_lt _ (by decide)
   positivity
  _<=2*(base*Az.card+extra*R.card+boost*T.card):=
   Nat.mul_le_mul_left 2
    (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left base f) _) _)
  _=_:=by ring
lemma uxF {w W WF s q T H J:ℕ}(hw:1< w)(hs:1<= s)(hH:H<= T)(x:I↪K)(y:I-> K[X])(hy: ∀ i,(y i).natDegree<= q)(k m b:I->ℕ)(c:R-> I)(d:R->ℕ)(marks: ∀ i,b i≠0 -> ∃ r,c r=i/\d r=b i)(R₀ T₀:Finset I)(base extra boost A:ℕ)(aq:0< base)(ap:0< A)(ag: ∀ i∈R₀,∃ r,c r=i/\d r=extra)(hm: ∀ i,m i=base+(if i∈R₀ then extra else 0)+(if i∈T₀ then boost else 0))(hb: ∀ i,b i=if i∈R₀ then extra else 0)(aj:W<=2*(base*A+extra*R₀.card+boost*T₀.card)-1)(f:KerDIdx w WF 1-> K[X])(F:ContactPoly (Polynomial K))(p:F=∑ e,cC (f e)*ucS e.1)(height:mixed q F<= H)(o:Irreducible F)(h:F.natDegree=1)(t:contactDeriv F=0)(ac:wdeg w F<= WF)(ao:w-1<= WF)(ah:Irreducible (liftCRat F))(ai:totalDegree F=5)(g:(F.coeff 1).natDegree=4)(l: ∀ j,(F.coeff j).natDegree<=5)(aa: ∀ i,twOrdGE (localized (x i) (y i) f) (k i))(ab: ∀ i,∃ a b,a+b=k i/\twCoeff (localized (x i) (y i) f) a b≠0)(ak: ∀ r,k (c r)=2)(am: ∀ r,evalXAt (F.coeff 1) (x (c r))≠0)(ad:(∑ i,Fintype.card (Seeds (m i) s q T))+
    (∑ r,Fintype.card (ubo.Tests (m (c r)) s (d r) J (T+s*H)))+
    Fintype.card (TotalSlots w (W-wdeg w F) (s-1) q (T-mixed q F) (J-5)) <
   Fintype.card (TotalSlots w W s q T J)+
    (∑ i,Fintype.card (Seeds (m i-k i) (s-1) q (T-H)))):
  ∃ (Q:BiPoly (Polynomial K))(E:Finset K),Q≠0/\Q.natDegree<= J+4*s /\
   E.card<= Fintype.card R*H/\(∀ j a,((Q.coeff j).coeff a).natDegree<= T+s*H) /\
   ucT.Weighted.ubm Q w+2*extra*R₀.card<= W+s*(WF-(w-1)) /\
   (∀ i,resultantOrder (m i) (k i) s<= lineOrd Q (x i) (y i)+(if i∈R₀ then 2*extra else 0)) /\
   ∀ z∉E,∀ (P:K[X])(Az:Finset I),P.natDegree<= w->evalContact (ubu F z) P=0 ->
    (∀ i,i∈Az↔P.eval (x i)=(y i).eval z) ->
    A<= Az.card->T₀⊆Az ->
    triEval Q z P=0:=by
 let JB:=W/(w-1)
 have af:Fintype.card (ExceptionalRows Empty s JB T H Empty.elim)=0:=by
  simp only[ExceptionalRows,Fintype.card_sigma,Fintype.sum_empty]
 have ae:Fintype.card (ExceptionalColumns Empty s JB T H Empty.elim Empty.elim)=0:=by
  simp only[ExceptionalColumns,Fintype.card_sigma,Fintype.sum_empty]
 have an:
   (∑ i,Fintype.card (Seeds (m i) s q T))+
    (∑ r,Fintype.card (ubo.Tests (m (c r)) s (d r) J (T+s*H)))+
    Fintype.card (ExceptionalRows Empty s JB T H Empty.elim)+
    Fintype.card (TotalSlots w (W-wdeg w F) (s-1) q (T-mixed q F) (J-5)) <
   Fintype.card (TotalSlots w W s q T J)+
    (∑ i,Fintype.card (Seeds (m i-k i) (s-1) q (T-H)))+
    Fintype.card (ExceptionalColumns Empty s JB T H Empty.elim Empty.elim):=by
  rw[af,ae,add_zero,add_zero];exact ad
 obtain ⟨u,v,n,td,pr,re,_⟩:=interpolate hw hs hH (le_refl JB) x y hy k m c
  (Empty.elim:Empty-> I) d Empty.elim f F p height o h t ah ai l aa ab
  Empty.elim Empty.elim Empty.elim (fun x=> x.elim) (fun x=> x.elim)
  (fun x=> x.elim) (fun x=> x.elim) an
 have deg:=uq4 F (source q T u) s J (l 0) g.le td
 obtain ⟨Q',E,qn,qd,ec,zd,wt,ordQ,cap⟩:=urR hw hs x y c (Empty.elim:Empty-> I)
  R₀ extra k m b d Empty.elim Empty.elim ag (fun i hi=> Or.inl (marks i hi))
  f F p height o h t ac ao g aa ak am
  u v n deg pr re Empty.elim (fun x=> x.elim) (fun x=> x.elim)
 refine ⟨Q',E,qn,qd,ec,zd,wt,ordQ,?_⟩;intro z hz P Az pd root fit many forced;have al:=uBiH base extra boost A W aq ap R₀ T₀ Az m b hm hb aj many forced;exact cap z hz P Az pd root fit al
end ProximityPrize.SubmissionBinaryLower.udj
section
namespace ProximityPrize.SubmissionBinaryLower.ueX
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY N)
open ubi ubw ucq ucZ
open udD (G_val)
open ucK uck ucz udC ueS
open udH uda udR
open ucF (cut)
open udj (regular three interpolate uxF)
open ucg (count)
open ubx (linePow udz)
open udo (CapWitness)
open ucV (evalXAt lineOrd)
open ucT.Weighted (ubm)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
def A6430:ℕ:=1476660
end ProximityPrize.SubmissionBinaryLower.ueX
end
namespace ProximityPrize.SubmissionBinaryLower.uBQ3
open udR ucF
open udH (diagonalTop)
set_option maxHeartbeats 1500000
end ProximityPrize.SubmissionBinaryLower.uBQ3
end
end UnitGroupOfExteriorGraphCapture6411
section UnitGroupOfGateMiddle41
set_option autoImplicit false
section
namespace ProximityPrize.SubmissionBinaryLower.ueX
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY N)
open ubi ubw ucq ucZ
open udD (G_val)
open ucK uck ucz udC ueS
open udH uda udR
open ucF (cut)
open udj (regular three interpolate uxF)
open ucg (count)
open ubx (linePow udz)
open udo (CapWitness)
open ucV (evalXAt lineOrd)
open ucT.Weighted (ubm)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private lemma uCHd:
  affineMoments 1048575 1154 13016 1155 =
   ![667590,513599240,0,538547066283380,0x6787149aa32890b,0,0,0]:=
 uel' (by decide +kernel)
private lemma uCHf:
  affineMoments 1048575 1154 13016 13015 =
   ![14359960,97517197470,0,0x16b478cef636336,0x3036646b95c3cfaf2d,0,0,0]:=udB_m uCHd (by decide +kernel)
private lemma uCHe:
  affineMoments 1048575 1154 13016 13016 =
   ![14361114,97532216780,0,0x16b55dfc1540f47,0x30393ca025168b8374,0,0,0]:=udB_s uCHf (by decide +kernel)
private lemma uCHg:
  moments 1048575 1154 13016 =
   (14361114,97532216780,0x16b55dfc1540f47,0x30393ca025168b8374):=by
 rw[uj1,uCHe];rfl
private lemma uCHY:
  affineMoments 1048575 1153 13011 1154 =
   ![666435,512266370,0,537149452789565,0x672b669b2f7951d,0,0,0]:=
 uel' (by decide +kernel)
private lemma uCHa:
  affineMoments 1048575 1153 13011 13010 =
   ![14342331,97358126858,0,0x16aafd960a2198d,0x301d7f4304445232cd,0,0,0]:=udB_m uCHY (by decide +kernel)
private lemma uCHZ:
  affineMoments 1048575 1153 13011 13011 =
   ![14343484,97373127388,0,0x16abe279cd3137b,0x30205646f3354fb409,0,0,0]:=udB_s uCHa (by decide +kernel)
private lemma uCHb:
  moments 1048575 1153 13011 =
   (14343484,97373127388,0x16abe279cd3137b,0x30205646f3354fb409):=by
 rw[uj1,uCHZ];rfl
private lemma uAv9:
  rankKerD 4622 1154=21844656292/\localMoment 4622 1154=76073152362128:=
 ubt.ubs' (by decide +kernel)
private lemma uAv8:
  rankKerD 4622 1153=21827957293/\localMoment 4622 1153=76007065396952:=
 ubt.ubs' (by decide +kernel)
private lemma uAv7:
  rankKerD 4621 1153=21817959620/\localMoment 4621 1153=75957791221237:=
 ubt.ubs' (by decide +kernel)
private lemma uAv6:
  rankKerD 4620 1153=21807964254/\localMoment 4620 1153=75908538366816:=
 ubt.ubs' (by decide +kernel)
private lemma uAv5:
  rankKerD 5918 1154=36752738044/\localMoment 5918 1154=0x91284c789890:=
 ubt.ubs' (by decide +kernel)
private lemma uAv4:
  rankKerD 5915 1153=36684917779/\localMoment 5915 1153=0x90cfa8629fc3:=
 ubt.ubs' (by decide +kernel)
attribute [local irreducible] rankKerD localMoment
def uATg (n₃:ℕ):ℕ:=2*(4622*A6430+1296*n₃)-1
noncomputable def uqH {u₀ u₁:I->K} {q:ℕ}(f:Model u₀ u₁ q)(i:I):ℕ:=
 4622+if i∈three f then 1296 else 0
def utg (q T H m k:ℕ):ℤ:=
 (rankKerD m 1154:ℤ)*(T+1)-q*localMoment m 1154 -
  ((rankKerD (m-k) 1153:ℤ)*((T:ℤ)-H+1)-q*localMoment (m-k) 1153)
def uAFK (q T H:ℕ)(n₀ n₁ n₃:ℤ):ℤ:=
 let c:=utg q T H 4622 2
 2097152*c+n₀*(utg q T H 4622 0-c) +
  n₁*(utg q T H 4622 1-c)+n₃*(utg q T H 5918 3-c)
def uuY (q:ℕ)(W WF:ℤ)(H:ℕ)(n₀ n₁ n₃:ℤ):ℤ:=
 let T:=1411476211*q
 ((W+1)*(((T:ℤ)+1)*14361114-q*97532216780) -
  (((T:ℤ)+1)*0x16b55dfc1540f47-q*0x30393ca025168b8374)) -
 ((W-WF+2)*(((T:ℤ)-H+1)*14343484-q*97373127388) -
  (((T:ℤ)-H+1)*0x16abe279cd3137b-q*0x30205646f3354fb409)) -
 2*uAFK q T H n₀ n₁ n₃
def u4Z (q:ℕ)(upper:Bool)(t n₀ n₁ n₃:ℤ):ℤ:=
 if q=1 then
  if upper=false then
   -0x173ddafc8af1c8b0bd1+0x47ed12f90db254*t+0xc88327765107a8*n₀+0x643e9d93470546*n₁ -0x5309e748db227e*n₃
  else
   -0x173dc6fc6d5db9a4e97+0x47ed12d525667c*t+0xc8832712372fbc*n₀+0x643e9d613b93ce*n₁ -0x53099eaea40ee2*n₃
 else
  if upper=false then
   -0x2e7bb5f8cf2b54e5dd2+0x8fda25f140876c*t+0x191064eea3febb2*n₀+0xc87d3b255d01c0*n₁ -0xa613ce90b99776*n₃
  else
   -0x2e7b8df8940336ce35e+0x8fda25a96fefbc*t+0x191064e220c3bda*n₀+0xc87d3ac1461ed0*n₁ -0xa6133d5c4b703e*n₃
lemma uAwB (q:ℕ)(a:q=1\/q=2)(upper:Bool)(t n₀ n₁ n₃:ℤ):
  uuY q (9244*A6430-1+2592*n₃) (t+5242874)
   ((if upper then 42 else 0)*q) n₀ n₁ n₃ =
  u4Z q upper t n₀ n₁ n₃:=by
 rcases a with rfl | rfl<;>cases upper <;>
  norm_num[uuY,u4Z,uAFK,utg,A6430,
   uAv9.1,uAv9.2,uAv8.1,uAv8.2,
   uAv7.1,uAv7.2,uAv6.1,uAv6.2,
   uAv5.1,uAv5.2,uAv4.1,uAv4.2] <;>
  ring
private lemma uCH1 (q:ℕ)(W WF:ℤ)(H:ℕ)(n₀ n₁ n₃:ℤ)(e:0<q)(d:H<=42*q)(p0:0<uuY q W WF 0 n₀ n₁ n₃)(p1:0<uuY q W WF (42*q) n₀ n₁ n₃):
  0<uuY q W WF H n₀ n₁ n₃:=by
 have b:(42*(q:ℤ))*uuY q W WF H n₀ n₁ n₃ =
   ((42*(q:ℤ))-H)*uuY q W WF 0 n₀ n₁ n₃ +
   (H:ℤ)*uuY q W WF (42*q) n₀ n₁ n₃:=by
  unfold uuY uAFK utg
  push_cast;ring
 by_contra! hle
 have c:42*(q:ℤ)*uuY q W WF H n₀ n₁ n₃<=0:=
  mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
 have h1:0<=(H:ℤ):=Int.natCast_nonneg H;have h2:0<=42*(q:ℤ)-H:=by omega
 rcases (show 0<(H:ℤ)\/0<42*(q:ℤ)-H by omega) with a | a
 .have:=mul_pos a p1;have:=mul_nonneg h2 p0.le;omega
 .have:=mul_pos a p0;have:=mul_nonneg h1 p1.le;omega
def uAYr (q:ℕ)(t n₀ n₁ n₃:ℤ):Prop:=
 0<u4Z q false t n₀ n₁ n₃ /\
 0<u4Z q true t n₀ n₁ n₃
lemma uCH2 (q:ℕ)(b:q=1\/q=2)(t n₀ n₁ n₃:ℕ)(d:n₃<=96471)(e:n₃<=t)(a: ¬uAYr q t n₀ n₁ n₃):
  t+5242874<=5693080/\n₀+n₁<=243500+2*n₃:=by
 have c:1000*t+1392*(n₀+n₁)<=338877000+1154*n₃:=by
  unfold uAYr at a
  push Not at a
  by_cases h0:0<u4Z q false t n₀ n₁ n₃
  .have h1:=a h0
   rcases b with rfl | rfl<;>unfold u4Z at h1<;>omega
  .have h1:u4Z q false t n₀ n₁ n₃<=0:=le_of_not_gt h0
   rcases b with rfl | rfl<;>unfold u4Z at h1<;>omega
 omega
def uAn6 (u₀ u₁:I->K)(q:ℕ)(S:Finset K)(P:K->K[X])(Az:K->Finset I):Prop:=
 ∃ Q:BiPoly (Polynomial K),Q≠0/\Q.natDegree<=17633 /\
  (∀ j a,((Q.coeff j).coeff a).natDegree<=1411524679*q) /\
  ubm Q wY<=19466554555 /\
  (∀ z∈S,BCHKSSubstitutionVanish.triEval Q z (P z)=0) /\
  (∀ z∈S,(ubm Q wY:ℤ) -
   (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(4622:ℤ)*((Az z).card-(A6430:ℤ))<=106745000)
private lemma uCHz {u₀ u₁:I->K} {q:ℕ}(f:Model u₀ u₁ q)(T H:ℕ)(a: ∀ i,f.k i<=3):
  (∑ i:I,utg q T H (uqH f i) (f.k i)) =
   uAFK q T H (count f.k 0) (count f.k 1) (count f.k 3):=by
 let c:=utg q T H 4622 2
 have b (i:I):
   utg q T H (uqH f i) (f.k i) =
   c+(if f.k i=0 then utg q T H 4622 0-c else 0) +
    (if f.k i=1 then utg q T H 4622 1-c else 0) +
    (if f.k i=3 then utg q T H 5918 3-c else 0):=by
  have d:=a i
  interval_cases h:f.k i<;>simp[uqH,three,h,c]
 simp only[b,Finset.sum_add_distrib,<- Finset.sum_filter,
  Finset.sum_const,nsmul_eq_mul,Finset.card_univ,
  BinaryLargeGap.index_card,count,uAFK,c]
 rfl
private lemma uCH4 (W q T:ℕ)(h:1048575*13015<=W)(r:q*13015<=T+1):
  (linearDimension 1048575 W 1154 q T 13015 1:ℤ) =
   ((W:ℤ)+1)*(((T:ℤ)+1)*14361114-q*97532216780) -
    (((T:ℤ)+1)*0x16b55dfc1540f47-q*0x30393ca025168b8374):=by
 have a:=ulF 1048575 W 1154 q T 13015 1 (by decide) (by decide) h r
 dsimp only at a;rw[uCHg] at a;dsimp only at a
 zify at a
 linear_combination a
private lemma uCHy (W WF q T H:ℕ)(c:WF<=W)(b:H<=T)(h:1048575*13010<=W-WF)(r:q*13010<=T-H+1):
  (linearDimension 1048575 (W-WF) 1153 q (T-H) 13010 2:ℤ) =
   ((W:ℤ)-WF+2)*(((T:ℤ)-H+1)*14343484-q*97373127388) -
    (((T:ℤ)-H+1)*0x16abe279cd3137b-q*0x30205646f3354fb409):=by
 have a:=ulF 1048575 (W-WF) 1153 q (T-H) 13010 2 (by decide) (by decide) h r
 dsimp only at a;rw[uCHb] at a;dsimp only at a
 zify [c,b] at a
 linear_combination a
private lemma uCH3 (a n₃:ℕ)(b:a<=5872020):
  1048575*13015<=2*(4622*1476660+1296*n₃)-1 /\
  1048575*13010<=2*(4622*1476660+1296*n₃)-1-a /\
  a<=2*(4622*1476660+1296*n₃)-1:=by
 omega
lemma uCH0 {u₀ u₁:I->K} {q:ℕ}(c:q=1\/q=2)(f:Model u₀ u₁ q)(aE:5242874<=f.WF)(an:f.WF<=5872020)(height:mixed q f.F<=42*q)(m: ∀ i,f.k i<=3)(am:(three f).card<=96471)(vn:count f.k 3<=f.WF-5242874)(S:Finset K)(P:K->K[X])(Az:K->Finset I)(deg: ∀ z∈S,(P z).natDegree<=wY)(aB: ∀ z∈S,evalContact (ubu f.F z) (P z)=0)(al: ∀ z∈S,A6430<=(Az z).card)(aa: ∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)(p: ∀ z∈S,three f ⊆ Az z)(ao: ∀ z∈S,G_val f.WF f.k (Az z)<=92500):
  uAn6 u₀ u₁ q S P Az \/
   (f.WF<=5693080/\count f.k 0+count f.k 1<=243500+2*count f.k 3):=by
 have v:(three f).card=count f.k 3:=rfl
 by_cases g:uAYr q (f.WF-5242874:ℕ) (count f.k 0) (count f.k 1) (count f.k 3)
 .left
  let H:=mixed q f.F;let T:=1411476211*q;let W:=uATg (three f).card
  have e:(W:ℤ)=9244*A6430-1+2592*((count f.k 3:ℕ):ℤ):=by
   dsimp only[W,uATg,A6430];rw[v];omega
  have t:((f.WF-5242874:ℕ):ℤ)+5242874=(f.WF:ℤ):=by omega
  have au:0<uuY q W f.WF 0 (count f.k 0) (count f.k 1) (count f.k 3):=by
   have he:=uAwB q c false (f.WF-5242874:ℕ) (count f.k 0) (count f.k 1) (count f.k 3);rw[ite_eq_right Bool.false_ne_true,zero_mul,<- e,t] at he;exact he.symm ▸ g.1
  have av:0<uuY q W f.WF (42*q) (count f.k 0) (count f.k 1) (count f.k 3):=by
   have he:=uAwB q c true (f.WF-5242874:ℕ) (count f.k 0) (count f.k 1) (count f.k 3);rw[ite_eq_left rfl,<- e,t] at he;exact he.symm ▸ g.2
  have l:0<uuY q W f.WF H (count f.k 0) (count f.k 1) (count f.k 3):=
   uCH1 q W f.WF H (count f.k 0) (count f.k 1) (count f.k 3)
    (by rcases c with rfl | rfl<;>decide) height au av
  have n:H<=T:=height.trans (Nat.mul_le_mul_right q (by decide))
  obtain ⟨hsr,hcr,hWle⟩:=uCH3 f.WF (three f).card an;have az:q*13015<=T+1:=by rcases c with rfl | rfl<;>decide
  have ay:q*13010<=T-H+1:=by rcases c with rfl | rfl<;>omega
  have ak (i:I):
    utg q T H (uqH f i) (f.k i) =
     (Fintype.card (Seeds (uqH f i) 1154 q T):ℤ) -
      Fintype.card (Seeds (uqH f i-f.k i) 1153 q (T-H)):=by
   have hd:uqH f i<=5918:=by unfold uqH;split_ifs<;>omega
   have aw:q*(1154+2*uqH f i)<=T+1:=by rcases c with rfl | rfl<;>omega
   have ax:q*(1153+2*(uqH f i-f.k i))<=T-H+1:=by
    have:=Nat.sub_le (uqH f i) (f.k i);rcases c with rfl | rfl<;>omega
   have a:=udb (uqH f i) 1154 q T aw;have b:=udb (uqH f i-f.k i) 1153 q (T-H) ax;unfold utg
   zify [n] at a b
   linarith only[a,b]
  have aD:=(uki wY W 1154 q T 13015 (by decide) hsr).1
  have aC:=(uki wY (W-f.WF) 1153 q (T-H) 13010 (by decide) hcr).2
  have aA:=uCH4 W q T hsr az;have ap:=uCHy W f.WF q T H hWle n hcr ay
  have ag:
    (∑ i,Fintype.card (Seeds (uqH f i) 1154 q T)) +
     Fintype.card (TotalSlots wY (W-wdeg wY f.F) 1153 q (T-H) 13010) <
    Fintype.card (TotalSlots wY W 1154 q T 13015) +
     ∑ i,Fintype.card (Seeds (uqH f i-f.k i) 1153 q (T-H)):=by
   rw[f.fw]
   have aj:(linearDimension wY (W-f.WF) 1153 q (T-H) 13010 2:ℤ) +
     2*(∑ i,utg q T H (uqH f i) (f.k i)) <
     (linearDimension wY W 1154 q T 13015 1:ℤ):=by
    rw[uCHz f T H m]
    change (linearDimension 1048575 (W-f.WF) 1153 q (T-H) 13010 2:ℤ)+_ <
     (linearDimension 1048575 W 1154 q T 13015 1:ℤ)
    rw[aA,ap];unfold uuY at l;dsimp only[T,H,W] at l ⊢;linarith only[l]
   simp only[ak,Finset.sum_sub_distrib,<- Nat.cast_sum] at aj;omega
  obtain ⟨Q,E,qn,qd,exc,zcap,wt,ord,roots⟩:=uxF
   (R:=Fin 0) (w:=wY) (W:=W) (WF:=f.WF) (s:=1154) (q:=q) (T:=T) (H:=H) (J:=13015)
   (by decide) (by decide) n BinaryIRSProfile.domain (linePow u₀ u₁ q)
   (ubx.ugF u₀ u₁ q) f.k (uqH f) (fun _=> 0)
   Fin.elim0 (fun _=> 0) (fun _ h=> (h rfl).elim) ∅ (three f) 4622 0 1296 A6430
   (by decide) (by decide) (fun _ h=> (Finset.notMem_empty _ h).elim)
   (fun i=> by simp[uqH]) (fun i=> by simp) (by simp[W,uATg])
   f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.fw.le f.lower f.lifted
   (urD f.F f.slope (f.degree 0) f.quartic) f.quartic f.degree f.ord f.exactOrd
   (fun r=> r.elim0) (fun r=> r.elim0)
   (by simpa only[Finset.univ_eq_empty,Finset.sum_empty,add_zero] using ag)
  simp only[Fintype.card_fin,zero_mul] at exc;have ai:E = ∅ :=Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero exc);have y:ubm Q wY<=W+1154*(f.WF-(wY-1)):=by simpa using wt
  have ad:ubm Q wY<=19466554555:=by
   have:W+1154*(f.WF-(wY-1))<=19466554555:=by
    dsimp only[W,uATg,A6430];change 2*(4622*1476660+1296*(three f).card)-1+1154*(f.WF-1048574)<=_;omega
   exact y.trans this
  have ac: ∀ j a,((Q.coeff j).coeff a).natDegree<=1411524679*q:=by
   intro j a;have:=zcap j a;have:T+1154*H<=1411524679*q:=by dsimp only[T,H];omega
   exact (zcap j a).trans this
  have ab: ∀ z∈S,BCHKSSubstitutionVanish.triEval Q z (P z)=0:=fun z hz=>
   roots z (by simp[ai]) (P z) (Az z) (deg z hz) (aB z hz)
    (fun i=> by rw[udz];exact aa z hz i) (al z hz) (p z hz)
  have ah: ∀ z∈S,(ubm Q wY:ℤ) -
    (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
    2*(4622:ℤ)*((Az z).card-(A6430:ℤ))<=106745000:=by
   intro z hz
   have af (i:I):
     (9244:ℤ)+(if i∈three f then (2592:ℤ) else 0) +
      (1154:ℤ)*ucU.charge (f.k i) <=
      lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):=by
    have o:resultantOrder (uqH f i) (f.k i) 1154 <=
      lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):=by
     simpa using ord i
    have hk:=m i;unfold resultantOrder uqH at o;unfold ucU.charge;rw[min_eq_left hk]
    by_cases hi:i∈three f<;>simp only[hi,ite_true,ite_false,add_zero] at o ⊢ <;>
     interval_cases h:f.k i<;>simp at o ⊢<;>omega
   have d:=Finset.sum_le_sum (fun i (_:i∈Az z)=> af i)
   rw[Finset.sum_add_distrib,Finset.sum_add_distrib,<- Finset.sum_filter,
    Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr (p z hz),
    Finset.sum_const,Finset.sum_const,<- Finset.mul_sum] at d
   simp only[nsmul_eq_mul] at d;have aq:=urQ f m (Az z);have x:=ao z hz;rw[<- aq] at x;have ar:wY-1<=f.WF:=f.lower
   have ae:(ubm Q wY:ℤ) <=
     (9244*A6430-1+2592*((three f).card:ℤ))+1154*((f.WF:ℤ)-1048574):=by
    have:=Int.ofNat_le.mpr y
    push_cast [Nat.cast_sub ar] at this
    rw[e,<- v,show ((wY-1:ℕ):ℤ)=1048574 by decide] at this
    exact this
   push_cast at d ⊢
   linarith only[d,ae,x]
  exact ⟨Q,qn,qd.trans (by decide),ac,ad,ab,ah⟩
 .right
  have result:=uCH2 q c (f.WF-5242874) (count f.k 0) (count f.k 1) (count f.k 3) am vn g;omega
end ProximityPrize.SubmissionBinaryLower.ueX
end
section
namespace ProximityPrize.SubmissionBinaryLower.ueX
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY N)
open ubi ubw ucq ucZ
open udD (G_val)
open ucK uck ucz udC ueS
open udH uda udR
open ucF (cut)
open udj (regular three interpolate uxF)
open ucg (count)
open ubx (linePow udz)
open udo (CapWitness)
open ucV (evalXAt lineOrd)
open ucT.Weighted (ubm)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6500
private lemma uvr {R:Type} [Fintype R](m s b J T:ℕ)(e:2*m<= J+s)(d:b<= m)(n:ℕ)(g:R->ℕ)(a:Fintype.card R=n)(c: ∀j,g j=m):
  (∑j,Fintype.card (ubo.Tests (g j) s b J T)) =
  n*(feeRows m s b J*(T+1)):=by
 simp only[c,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,a,
  ubo.card_tests m s b J T e d]
 rfl
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
attribute [local irreducible] rankKerD localMoment
namespace uAZB
private lemma uow:
  affineMoments 1048575 2483 29409 2484 =
   ![3086370,5108971140,0,5357136858639930,0x8a77cba2b95130f9,0,0,0]:=
 uel' (by decide +kernel)
private lemma u2C:
  affineMoments 1048575 2483 29409 29408 =
   ![69952124,1071316858278,0,0xf96f651ffa42112,0x4ac8d63c3c18f67d4d3,0,0,0]:=udB_m uow (by decide +kernel)
private lemma uox:
  affineMoments 1048575 2483 29409 29409 =
   ![69954607,1071389878342,0,0xf973bf5251ae9b7,0x4acaca359313cb0df33,0,0,0]:=udB_s u2C (by decide +kernel)
private lemma uoy:
  moments 1048575 2483 29409 =
   (69954607,1071389878342,0xf973bf5251ae9b7,0x4acaca359313cb0df33):=by
 rw[uj1,uox];rfl
private lemma uot:
  affineMoments 1048575 2482 29404 2483 =
   ![3083886,5102803368,0,5350669490198916,0x8a3ebe89754c0fb7,0,0,0]:=
 uel' (by decide +kernel)
private lemma u2B:
  affineMoments 1048575 2482 29404 29403 =
   ![69912786,1070522548348,0,0xf9400cee1434560,0x4ab75ed0080ab4cac6b,0,0,0]:=udB_m uot (by decide +kernel)
private lemma uou:
  affineMoments 1048575 2482 29404 29404 =
   ![69915268,1070595526594,0,0xf944667d11abb11,0x4ab9526a523cb072cd6,0,0,0]:=udB_s u2B (by decide +kernel)
private lemma uov:
  moments 1048575 2482 29404 =
   (69915268,1070595526594,0xf944667d11abb11,0x4ab9526a523cb072cd6):=by
 rw[uj1,uou];rfl
private lemma uuX:
  rankKerD 10199 2483=229456856670/\localMoment 10199 2483=0x63efc78bc2f37:=
 ubt.ubs' (by decide +kernel)
private lemma uuW:
  rankKerD 10199 2482=229375069584/\localMoment 10199 2482=0x63e57331e5029:=
 ubt.ubs' (by decide +kernel)
private lemma u4Y:
  rankKerD 10197 2483=229361712543/\localMoment 10197 2483=0x63e0bed226ee3:=
 ubt.ubs' (by decide +kernel)
private lemma uuT:
  rankKerD 10196 2482=229232414583/\localMoment 10196 2482=0x63cee8ff6db9c:=
 ubt.ubs' (by decide +kernel)
private lemma uuS:
  rankKerD 10428 2483=240482233878/\localMoment 10428 2483=0x6ad077962dba1:=
 ubt.ubs' (by decide +kernel)
private lemma uuR:
  rankKerD 10426 2482=240298909318/\localMoment 10426 2482=0x6ab5b7d936c8c:=
 ubt.ubs' (by decide +kernel)
private lemma u4X:
  rankKerD 10195 2483=229266588284/\localMoment 10195 2483=0x63d1b79af5c27:=
 ubt.ubs' (by decide +kernel)
private lemma uuQ:
  rankKerD 10193 2482=229089804267/\localMoment 10193 2482=0x63b86231f7697:=
 ubt.ubs' (by decide +kernel)
private lemma uuV:
  rankKerD 13463 2483=411206738238/\localMoment 13463 2483=0xe5bfae829d937:=
 ubt.ubs' (by decide +kernel)
private lemma uuU:
  rankKerD 13460 2482=410864547351/\localMoment 13460 2482=0xe580b16d79a9c:=
 ubt.ubs' (by decide +kernel)
noncomputable def ufJ {u₀ u₁:I->K} {q:ℕ}(f:Model u₀ u₁ q):ℕ:=
 20390*A6430+466*(regular f).card+2*235680+6540*(three f).card -
  2*(f.WF-5242874)-1
noncomputable def ucC {u₀ u₁:I->K} {q:ℕ}(f:Model u₀ u₁ q)(i:I):ℕ:=
 if f.k i=0 then 10199
 else if f.k i=1 then 10197
 else if f.k i=2 then (if i∈regular f then 10428 else 10195)
 else 13463
noncomputable def ufg {u₀ u₁:I->K} {q:ℕ}(f:Model u₀ u₁ q)(i:I):ℕ:=
 if i∈regular f then 233 else 0
def uc6 (q T H m k:ℕ):ℤ:=
 (rankKerD m 2483:ℤ)*(T+1)-q*localMoment m 2483 -
  ((rankKerD (m-k) 2482:ℤ)*((T:ℤ)-H+1)-q*localMoment (m-k) 2482)
def uhE (q T H:ℕ)(n₀ n₁ n₃ a b:ℕ):ℤ:=
 (n₀:ℤ)*uc6 q T H 10199 0 +
 (n₁:ℤ)*uc6 q T H 10197 1 +
 (b:ℤ)*uc6 q T H 10195 2 +
 (a:ℤ)*uc6 q T H 10428 2 +
 (n₃:ℤ)*uc6 q T H 13463 3
def ueB (q:ℕ)(W WF:ℤ)(H n₀ n₁ n₃ a b:ℕ):ℤ:=
 let T:=658130914*q
 ((W+1)*(((T:ℤ)+1)*69954607-q*1071389878342) -
  (((T:ℤ)+1)*0xf973bf5251ae9b7-q*0x4acaca359313cb0df33)) -
 ((W-WF+2)*(((T:ℤ)-H+1)*69915268-q*1070595526594) -
  (((T:ℤ)-H+1)*0xf944667d11abb11-q*0x4ab9526a523cb072cd6)) -
 2*(uhE q T H n₀ n₁ n₃ a b +
  (a:ℤ)*(feeRows 10428 2483 233 29408:ℤ)*((T:ℤ)+2483*H+1))
def ug6 (q:ℕ)(upper:Bool)(t n₀ n₁ n₃ a:ℤ):ℤ:=
 if q=1 then
  if upper=false then
   -0x3427bf7f8e0dbd5fdc3+0xa348e068b44910*t+0x1bc3a42aec77a0c*n₀+0xde0e5b1f57d8e2*n₁ -0xabf07513be75d4*n₃+175644544318*a
  else
   -0x34273148b1386a26035+0xa348de5ba0ac18*t+0x1bc3a5939676b64*n₀+0xde0e7474362a6e*n₁ -0xabecc4b5d520e8*n₃+296421849274*a
 else
  if upper=false then
   -0x684f7efdc7cbc8ac2ec+91921099670876914*t+0x3787485523be092*n₀+0x1bc1cb6390688f2*n₁ -96793213227685632*n₃+351289088636*a
  else
   -0x684e62900e2122387d0+91921082052229378*t+0x37874b2677bc342*n₀+0x1bc1ce8e2c32c0a*n₁ -96785101178285352*n₃+592843698548*a
lemma unk (q:ℕ)(c:q=1\/q=2)(upper:Bool)(t:ℤ)(n₀ n₁ n₃ a b:ℕ)(d:n₀+n₁+n₃+a+b=2097152):
  ueB q (20390*A6430-1+466*(a:ℤ)+2*(235680-t)+6540*(n₃:ℤ))
   (t+5242874) ((if upper then 42 else 0)*q) n₀ n₁ n₃ a b =
  ug6 q upper t n₀ n₁ n₃ b:=by
 have part:(a:ℤ)=2097152-(n₀:ℤ)-n₁-n₃-b:=by omega
 rcases c with rfl | rfl<;>cases upper <;>
  norm_num[ueB,ug6,uhE,uc6,feeRows,A6430,
   uuX.1,uuX.2,uuW.1,uuW.2,
   u4Y.1,u4Y.2,uuT.1,uuT.2,
   uuS.1,uuS.2,uuR.1,uuR.2,
   u4X.1,u4X.2,uuQ.1,uuQ.2,
   uuV.1,uuV.2,uuU.1,uuU.2,part] <;>
  ring
private lemma usC (q:ℕ)(W WF:ℤ)(H n₀ n₁ n₃ b c:ℕ)(g:0<q)(f:H<=42*q)(p0:0<ueB q W WF 0 n₀ n₁ n₃ b c)(p1:0<ueB q W WF (42*q) n₀ n₁ n₃ b c):
  0<ueB q W WF H n₀ n₁ n₃ b c:=by
 have d:(42*(q:ℤ))*ueB q W WF H n₀ n₁ n₃ b c =
   ((42*(q:ℤ))-H)*ueB q W WF 0 n₀ n₁ n₃ b c +
   (H:ℤ)*ueB q W WF (42*q) n₀ n₁ n₃ b c:=by
  unfold ueB uhE uc6
  push_cast;ring
 by_contra! hle
 have e:42*(q:ℤ)*ueB q W WF H n₀ n₁ n₃ b c<=0:=
  mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
 have h1:0<=(H:ℤ):=Int.natCast_nonneg H;have h2:0<=42*(q:ℤ)-H:=by omega
 rcases (show 0<(H:ℤ)\/0<42*(q:ℤ)-H by omega) with a | a
 .have:=mul_pos a p1;have:=mul_nonneg h2 p0.le;omega
 .have:=mul_pos a p0;have:=mul_nonneg h1 p1.le;omega
def ulO (q:ℕ)(t n₀ n₁ n₃ a:ℤ):Prop:=
 0<ug6 q false t n₀ n₁ n₃ a /\
 0<ug6 q true t n₀ n₁ n₃ a
lemma usD (q:ℕ)(c:q=1\/q=2)(t n₀ n₁ n₃ b:ℕ)(h3:n₃<=t)(e:n₃<=96471)(a: ¬ulO q t n₀ n₁ n₃ b):
  1000*t+1360*(n₀+n₁)<=334947000+1053*n₃:=by
 have d:1000*t+1360*(n₀+n₁)<=334947000+1053*n₃:=by
  unfold ulO at a
  push Not at a
  by_cases h0:0<ug6 q false t n₀ n₁ n₃ b
  .have h1:=a h0
   rcases c with rfl | rfl<;>unfold ug6 at h1<;>omega
  .have h1:ug6 q false t n₀ n₁ n₃ b<=0:=le_of_not_gt h0
   rcases c with rfl | rfl<;>unfold ug6 at h1<;>omega
 exact d
def uj2 (u₀ u₁:I->K)(q:ℕ)(S:Finset K)(P:K->K[X])(Az:K->Finset I):Prop:=
 ∃ (Q:BiPoly (Polynomial K)) (E:Finset K),Q≠0/\Q.natDegree<=39340 /\
  E.card<=2097152*(42*q) /\
  (∀ j a,((Q.coeff j).coeff a).natDegree<=658235200*q) /\
  ubm Q wY<=42271897085 /\
  (∀ z∈S,z ∉ E->BCHKSSubstitutionVanish.triEval Q z (P z)=0) /\
  (∀ z∈S,(ubm Q wY:ℤ) -
   (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(10198:ℤ)*((Az z).card-(A6430:ℤ))<=229492500)
private lemma un8 (W q T:ℕ)(h:1048575*29408<=W)(r:q*29408<=T+1):
  (linearDimension 1048575 W 2483 q T 29408 1:ℤ) =
   ((W:ℤ)+1)*(((T:ℤ)+1)*69954607-q*1071389878342) -
    (((T:ℤ)+1)*0xf973bf5251ae9b7-q*0x4acaca359313cb0df33):=by
 have a:=ulF 1048575 W 2483 q T 29408 1 (by decide) (by decide) h r
 dsimp only at a;rw[uoy] at a;dsimp only at a
 zify at a
 linear_combination a
private lemma un5 (W WF q T H:ℕ)(c:WF<=W)(b:H<=T)(h:1048575*29403<=W-WF)(r:q*29403<=T-H+1):
  (linearDimension 1048575 (W-WF) 2482 q (T-H) 29403 2:ℤ) =
   ((W:ℤ)-WF+2)*(((T:ℤ)-H+1)*69915268-q*1070595526594) -
    (((T:ℤ)-H+1)*0xf944667d11abb11-q*0x4ab9526a523cb072cd6):=by
 have a:=ulF 1048575 (W-WF) 2482 q (T-H) 29403 2 (by decide) (by decide) h r
 dsimp only at a;rw[uov] at a;dsimp only at a
 zify [c,b] at a
 linear_combination a
private lemma usG
  {d:Type} [Field d] [CharP d 2]
  {c l:Type*} [Fintype c] [DecidableEq c] [Fintype l]
  {w W WF s q T H J:ℕ}(hw:1<w)(hs:1<=s)(hH:H<=T)(x:c ↪ d)(y:c->d[X])(hy: ∀ i,(y i).natDegree<=q)(k m b:c->ℕ)(f:l->c)(g:l->ℕ)(R₀:Finset c)(extra:ℕ)(aj: ∀ i∈R₀,∃ r,f r=i/\g r=extra)(marks: ∀ i,b i≠0 -> ∃ r,f r=i/\g r=b i)(h:KerDIdx w WF 1->d[X])(F:ContactPoly (Polynomial d))(ab:F = ∑ e,cC (h e)*ucS e.1)(height:mixed q F<=H)(aa:Irreducible F)(p:F.natDegree=1)(ac:contactDeriv F=0)(af:wdeg w F<=WF)(ap:w-1<=WF)(ak:Irreducible (liftCRat F))(al:totalDegree F=5)(o:(F.coeff 1).natDegree=4)(t: ∀ j,(F.coeff j).natDegree<=5)(ad: ∀ i,twOrdGE (localized (x i) (y i) h) (k i))(ae: ∀ i,∃ a b,a+b=k i/\twCoeff (localized (x i) (y i) h) a b≠0)(am: ∀ r,k (f r)=2)(an: ∀ r,evalXAt (F.coeff 1) (x (f r))≠0)(ag:(∑ i,Fintype.card (Seeds (m i) s q T)) +
    (∑ r,Fintype.card (ubo.Tests (m (f r)) s (g r) J (T+s*H))) +
    Fintype.card (TotalSlots w (W-wdeg w F) (s-1) q (T-mixed q F) (J-5)) <
   Fintype.card (TotalSlots w W s q T J) +
    (∑ i,Fintype.card (Seeds (m i-k i) (s-1) q (T-H)))):
  ∃ (Q:BiPoly (Polynomial d))(E:Finset d),Q≠0/\Q.natDegree<=J+4*s /\
   E.card<=Fintype.card l*H/\(∀ j a,((Q.coeff j).coeff a).natDegree<=T+s*H) /\
   ubm Q w+2*extra*R₀.card<=W+s*(WF-(w-1)) /\
   (∀ i,resultantOrder (m i) (k i) s<=lineOrd Q (x i) (y i)+(if i∈R₀ then 2*extra else 0)) /\
   ∀ z ∉ E,∀ (P:d[X])(Az:Finset c),P.natDegree<=w->evalContact (ubu F z) P=0 ->
    (∀ i,i∈Az↔P.eval (x i)=(y i).eval z) ->
    W<(∑ i,if i∈Az then 2*m i else 2*b i) ->
    BCHKSSubstitutionVanish.triEval Q z P=0:=by
 let JB:=W/(w-1)
 have ai:Fintype.card (ExceptionalRows Empty s JB T H Empty.elim)=0:=by
  simp only[ExceptionalRows,Fintype.card_sigma,Fintype.sum_empty]
 have ah:Fintype.card (ExceptionalColumns Empty s JB T H Empty.elim Empty.elim)=0:=by
  simp only[ExceptionalColumns,Fintype.card_sigma,Fintype.sum_empty]
 have ao:
   (∑ i,Fintype.card (Seeds (m i) s q T)) +
    (∑ r,Fintype.card (ubo.Tests (m (f r)) s (g r) J (T+s*H))) +
    Fintype.card (ExceptionalRows Empty s JB T H Empty.elim) +
    Fintype.card (TotalSlots w (W-wdeg w F) (s-1) q (T-mixed q F) (J-5)) <
   Fintype.card (TotalSlots w W s q T J) +
    (∑ i,Fintype.card (Seeds (m i-k i) (s-1) q (T-H))) +
    Fintype.card (ExceptionalColumns Empty s JB T H Empty.elim Empty.elim):=by
  rw[ai,ah,add_zero,add_zero];exact ag
 obtain ⟨u,v,n,td,pr,re,_⟩:=interpolate hw hs hH (le_refl JB) x y hy k m f
  (Empty.elim:Empty->c) g Empty.elim h F ab height aa p ac ak al t ad ae
  Empty.elim Empty.elim Empty.elim (fun x=> x.elim) (fun x=> x.elim)
  (fun x=> x.elim) (fun x=> x.elim) ao
 have deg:=udj.uq4 F (source q T u) s J (t 0) o.le td
 exact urR hw hs x y f (Empty.elim:Empty->c)
  R₀ extra k m b g Empty.elim Empty.elim aj (fun i hi=> Or.inl (marks i hi))
  h F ab height aa p ac af ap o ad am an
  u v n deg pr re Empty.elim (fun x=> x.elim) (fun x=> x.elim)
private lemma un7 {u₀ u₁:I->K} {q:ℕ}(f:Model u₀ u₁ q)(T H:ℕ)(m: ∀ i,f.k i<=3):
  let l:=Finset.univ.filter fun i:I=> f.k i=2/\i ∉ regular f
  (∑ i:I,uc6 q T H (ucC f i) (f.k i)) =
   uhE q T H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card l.card:=by
 dsimp only;let s0:=Finset.univ.filter fun i:I=> f.k i=0
 let d:=Finset.univ.filter fun i:I=> f.k i=1
 let a:=Finset.univ.filter fun i:I=> f.k i=2/\i ∉ regular f
 let b:=regular f;let e:=Finset.univ.filter fun i:I=> f.k i=3
 have j: ∀ i:I,
   uc6 q T H (ucC f i) (f.k i) =
   (if i∈s0 then uc6 q T H 10199 0 else 0) +
   (if i∈d then uc6 q T H 10197 1 else 0) +
   (if i∈a then uc6 q T H 10195 2 else 0) +
   (if i∈b then uc6 q T H 10428 2 else 0) +
   (if i∈e then uc6 q T H 13463 3 else 0):=by
  intro i;have n:=m i;have g (h:f.k i≠2):i ∉ regular f:=fun hr=> h (Finset.mem_filter.mp hr).2.1
  interval_cases hki:f.k i
  .have c:=g (by decide);simp[s0,d,a,b,e,hki,c,ucC]
  .have c:=g (by decide);simp[s0,d,a,b,e,hki,c,ucC]
  .by_cases hr:i∈regular f<;>simp[s0,d,a,b,e,hki,hr,ucC]
  .have c:=g (by decide);simp[s0,d,a,b,e,hki,c,ucC]
 simp only[j,Finset.sum_add_distrib,<- Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
 rfl
private lemma un6 {u₀ u₁:I->K} {q:ℕ}(f:Model u₀ u₁ q)(d: ∀ i,f.k i<=3)(aa:5242874<=f.WF)(z:f.WF<=5693080)(Az:Finset I)(j:A6430<=Az.card)(e:three f ⊆ Az)(g:0<=G_val f.WF f.k Az):
  ufJ f < ∑ i:I,if i∈Az then 2*ucC f i else 2*ufg f i:=by
 have p (i:I):
   ((if i∈Az then 2*ucC f i else 2*ufg f i:ℕ):ℤ) =
    (if i∈regular f then (466:ℤ) else 0) +
    (if i∈three f then (6536:ℤ) else 0) +
    (if i∈Az then (20390:ℤ)+(if f.k i=0 then 8 else 0)+(if f.k i=1 then 4 else 0) else 0):=by
  have x:=d i;have c (h:f.k i≠2):i ∉ regular f:=fun hr=> h (Finset.mem_filter.mp hr).2.1
  by_cases a:i∈Az
  .interval_cases hki:f.k i
   .have b:=c (by decide);simp[a,b,three,hki,ucC]
   .have b:=c (by decide);simp[a,b,three,hki,ucC]
   .by_cases hr:i∈regular f<;>simp[a,hr,three,hki,ucC]
   .have b:=c (by decide);simp[a,b,three,hki,ucC]
  .have n3:i ∉ three f:=fun h3=> a (e h3)
   by_cases hr:i∈regular f<;>simp[a,hr,n3,ufg]
 have r:((∑ i:I,if i∈Az then 2*ucC f i else 2*ufg f i:ℕ):ℤ) =
   466*((regular f).card:ℤ)+6536*((three f).card:ℤ)+20390*(Az.card:ℤ) +
   8*((Az.filter fun i=> f.k i=0).card:ℤ) +
   4*((Az.filter fun i=> f.k i=1).card:ℤ):=by
  rw[Nat.cast_sum]
  simp only[p,Finset.sum_add_distrib,<- Finset.sum_filter,
   Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
  ring
 have l:(Az.filter fun i=> 3<=f.k i).card=(three f).card:=by
  have t:(Az.filter fun i=> 3<=f.k i)=three f:=by
   ext i;simp only[Finset.mem_filter,three,Finset.mem_univ,true_and];have x:=d i;constructor
   .intro h;omega
   .intro h;exact ⟨e (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩),by omega⟩
  rw[t]
 have n:(Az.filter fun i=> f.k i=0).card+(Az.filter fun i=> f.k i=1).card +
   (Az.filter fun i=> f.k i=2).card+(Az.filter fun i=> 3<=f.k i).card=Az.card:=by
  have y: ∀ i∈Az,
    (if f.k i=0 then 1 else 0)+(if f.k i=1 then 1 else 0) +
    (if f.k i=2 then 1 else 0)+(if 3<=f.k i then 1 else 0)=1:=by
   intro i _;have:=d i;interval_cases f.k i<;>decide
  have hs:=Finset.sum_congr (s₁:=Az) rfl y
  simp only[Finset.sum_add_distrib,Finset.sum_ite,Finset.sum_const_zero,add_zero,
   Finset.sum_const,smul_eq_mul,mul_one] at hs
  exact hs
 have v:G_val f.WF f.k Az =
   (f.WF:ℤ)-1048574+((Az.filter fun i=> f.k i=0).card:ℤ) -
    ((Az.filter fun i=> f.k i=1).card:ℤ)-3*((Az.filter fun i=> f.k i=2).card:ℤ) -
    5*((three f).card:ℤ):=by
  unfold G_val;rw[l,show ((wY-1:ℕ):ℤ)=1048574 by decide]
  push_cast
  ring
 have w:(ufJ f:ℤ) =
   20390*A6430-1+466*((regular f).card:ℤ) +
    2*(235680-((f.WF-5242874:ℕ):ℤ))+6540*((three f).card:ℤ):=by
  unfold ufJ A6430;omega
 apply Int.ofNat_lt.mp;rw[r,w];rw[v] at g;change (A6430:ℕ)<=Az.card at j;have a:(1476660:ℤ)<=(Az.card:ℤ):=by exact_mod_cast j
 have o:((Az.filter fun i=> f.k i=0).card:ℤ) +
   ((Az.filter fun i=> f.k i=1).card:ℤ)+((Az.filter fun i=> f.k i=2).card:ℤ) +
   ((three f).card:ℤ)=(Az.card:ℤ):=by
  rw[<- l];exact_mod_cast n
 have m:(A6430:ℤ)=1476660:=rfl;rw[m];have s:((f.WF-5242874:ℕ):ℤ)=(f.WF:ℤ)-5242874:=by omega
 rw[s];linarith only[g,a,o]
private lemma usE (a b n₃:ℕ)(d:5242874<=a)(c:a<=5693080)(e:2097152-243500-289412<=b):
  let W:=20390*1476660+466*b+2*235680+6540*n₃-2*(a-5242874)-1
  1048575*29408<=W/\1048575*29403<=W-a/\a<=W:=by
 dsimp only;omega
private lemma usF (a c n₃ b:ℕ)(f:5242874<=a)(e:a<=5693080)(d:n₃<=96471)(g:b+466*c <=
   (20390*1476660+466*c+2*235680+6540*n₃-2*(a-5242874)-1) +
    2483*(a-1048574)):
  b<=42271897085:=by
 omega
lemma usB {u₀ u₁:I->K} {q:ℕ}(d:q=1\/q=2)(f:Model u₀ u₁ q)(y:5242874<=f.WF)(x:f.WF<=5693080)(height:mixed q f.F<=42*q)(g: ∀ i,f.k i<=3)(h3:count f.k 3<=f.WF-5242874)(aR:count f.k 0+count f.k 1<=243500+2*count f.k 3)(ak:(Finset.univ.filter fun i:I=> f.k i=2/\i ∉ regular f).card +
   3*(three f).card<=289412)(ae:(three f).card<=96471)(S:Finset K)(P:K->K[X])(Az:K->Finset I)(deg: ∀ z∈S,(P z).natDegree<=wY)(aM: ∀ z∈S,evalContact (ubu f.F z) (P z)=0)(aA: ∀ z∈S,A6430<=(Az z).card)(aj: ∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)(aa: ∀ z∈S,three f ⊆ Az z)(am: ∀ z∈S,0<=G_val f.WF f.k (Az z))(al: ∀ z∈S,G_val f.WF f.k (Az z)<=92500):
  uj2 u₀ u₁ q S P Az \/
   (1000*(f.WF-5242874)+1360*(count f.k 0+count f.k 1)<=334947000+1053*count f.k 3):=by
 let c:=Finset.univ.filter fun i:I=> f.k i=2/\i ∉ regular f
 have t:(three f).card=count f.k 3:=rfl
 have ad:count f.k 0+count f.k 1+count f.k 3+(regular f).card+c.card=2097152:=by
  have hp: ∀ i:I,
    (if f.k i=0 then 1 else 0)+(if f.k i=1 then 1 else 0) +
    (if f.k i=3 then 1 else 0)+(if i∈regular f then 1 else 0) +
    (if f.k i=2/\i ∉ regular f then 1 else 0)=1:=by
   intro i;have hk:=g i;have e (h:f.k i≠2):i ∉ regular f:=fun hr=> h (Finset.mem_filter.mp hr).2.1
   interval_cases hki:f.k i
   .simp[e (by decide)]
   .simp[e (by decide)]
   .by_cases hr:i∈regular f<;>simp[hr]
   .simp[e (by decide)]
  have hs:=Finset.sum_congr (s₁:=Finset.univ) rfl (fun i (_:i∈Finset.univ)=> hp i)
  simp only[Finset.sum_add_distrib,Finset.sum_ite,Finset.sum_const_zero,add_zero,
   Finset.sum_const,smul_eq_mul,mul_one,Finset.card_univ,BinaryLargeGap.index_card] at hs
  have az:(Finset.univ.filter fun i:I=> i∈regular f)=regular f:=by ext i;simp
  rw[az] at hs;exact hs
 by_cases n:ulO q (f.WF-5242874:ℕ) (count f.k 0) (count f.k 1) (count f.k 3) c.card
 .left
  let H:=mixed q f.F;let T:=658130914*q;let W:=ufJ f
  have m:(W:ℤ) =
    20390*A6430-1+466*((regular f).card:ℤ) +
    2*(235680-((f.WF-5242874:ℕ):ℤ))+6540*(count f.k 3:ℤ):=by
   dsimp only[W,ufJ,A6430];rw[t];omega
  have ac:((f.WF-5242874:ℕ):ℤ)+5242874=(f.WF:ℤ):=by omega
  have aF:0<ueB q W f.WF 0 (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card c.card:=by
   have he:=unk q d false (f.WF-5242874:ℕ) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card c.card ad;rw[ite_eq_right Bool.false_ne_true,zero_mul,<- m,ac] at he;exact he.symm ▸ n.1
  have aG:0<ueB q W f.WF (42*q) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card c.card:=by
   have he:=unk q d true (f.WF-5242874:ℕ) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card c.card ad;rw[ite_eq_left rfl,<- m,ac] at he;exact he.symm ▸ n.2
  have v:0<ueB q W f.WF H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card c.card:=
   usC q W f.WF H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card c.card
    (by rcases d with rfl | rfl<;>decide) height aF aG
  have hT:H<=T:=height.trans (Nat.mul_le_mul_right q (by decide))
  have aN:c.card+3*count f.k 3<=289412:=by rw[<- t];exact ak
  have ai:2097152-243500-289412<=(regular f).card:=by omega
  obtain ⟨hsr,hcr,hWle⟩:=usE f.WF (regular f).card (three f).card y x ai;have aK:q*29408<=T+1:=by rcases d with rfl | rfl<;>decide
  have aJ:q*29403<=T-H+1:=by rcases d with rfl | rfl<;>omega
  have ay (i:I):
    uc6 q T H (ucC f i) (f.k i) =
     (Fintype.card (Seeds (ucC f i) 2483 q T):ℤ) -
      Fintype.card (Seeds (ucC f i-f.k i) 2482 q (T-H)):=by
   have hd:ucC f i<=13463:=by unfold ucC;split_ifs<;>omega
   have aH:q*(2483+2*ucC f i)<=T+1:=by rcases d with rfl | rfl<;>omega
   have aI:q*(2482+2*(ucC f i-f.k i))<=T-H+1:=by
    have:=Nat.sub_le (ucC f i) (f.k i);rcases d with rfl | rfl<;>omega
   have a:=udb (ucC f i) 2483 q T aH;have b:=udb (ucC f i-f.k i) 2482 q (T-H) aI;unfold uc6
   zify [hT] at a b
   linarith only[a,b]
  have aQ:=(uki wY W 2483 q T 29408 (by decide) hsr).1
  have aP:=(uki wY (W-f.WF) 2482 q (T-H) 29403 (by decide) hcr).2
  have aL:=un8 W q T hsr aK;have aB:=un5 W f.WF q T H hWle hT hcr aJ;let R:=↥(regular f);have ab:Fintype.card R=(regular f).card:=Fintype.card_coe _
  have ag (r:R):ucC f r.val=10428:=by
   have hr:=(Finset.mem_filter.mp r.property).2.1;simp[ucC,hr,r.property]
  have af:
    (∑ r:R,Fintype.card (ubo.Tests (ucC f r.val) 2483 233 29408 (T+2483*H))) =
     (regular f).card*(feeRows 10428 2483 233 29408*(T+2483*H+1)):=by
   exact uvr 10428 2483 233 29408 (T+2483*H) (by decide)
    (by decide) _ (fun r:R=> ucC f r.val) ab ag
  have au:
    (∑ i,Fintype.card (Seeds (ucC f i) 2483 q T)) +
     (∑ r:R,Fintype.card (ubo.Tests (ucC f r.val) 2483 233 29408 (T+2483*H))) +
     Fintype.card (TotalSlots wY (W-wdeg wY f.F) 2482 q (T-H) 29403) <
    Fintype.card (TotalSlots wY W 2483 q T 29408) +
     ∑ i,Fintype.card (Seeds (ucC f i-f.k i) 2482 q (T-H)):=by
   rw[f.fw,af]
   have ax:(linearDimension wY (W-f.WF) 2482 q (T-H) 29403 2:ℤ) +
     2*((∑ i,uc6 q T H (ucC f i) (f.k i)) +
      ((regular f).card:ℤ)*(feeRows 10428 2483 233 29408:ℤ)*((T:ℤ)+2483*H+1)) <
     (linearDimension wY W 2483 q T 29408 1:ℤ):=by
    rw[un7 f T H g]
    change (linearDimension 1048575 (W-f.WF) 2482 q (T-H) 29403 2:ℤ)+_ <
     (linearDimension 1048575 W 2483 q T 29408 1:ℤ)
    rw[aL,aB];unfold ueB at v;dsimp only[T,H,W,c] at v ⊢;linarith only[v]
   simp only[ay,Finset.sum_sub_distrib,<- Nat.cast_sum] at ax
   have aO:(((regular f).card*(feeRows 10428 2483 233 29408*(T+2483*H+1)):ℕ):ℤ) =
     ((regular f).card:ℤ)*(feeRows 10428 2483 233 29408:ℤ)*((T:ℤ)+2483*H+1):=by
    push_cast;ring
   omega
  obtain ⟨Q,E,qn,qd,exc,zcap,wt,ord,roots⟩:=usG
   (w:=wY) (W:=W) (WF:=f.WF) (s:=2483) (q:=q) (T:=T) (H:=H) (J:=29408)
   (by decide) (by decide) hT BinaryIRSProfile.domain (linePow u₀ u₁ q)
   (ubx.ugF u₀ u₁ q) f.k (ucC f) (ufg f)
   (Subtype.val:R->I) (fun _=> 233) (regular f) 233
   (fun i hi=> ⟨⟨i,hi⟩,rfl,rfl⟩)
   (fun i hi=> by
    by_cases hr:i∈regular f
    .exact ⟨⟨i,hr⟩,rfl,by simp[ufg,hr]⟩
    .exact (hi (by simp[ufg,hr])).elim)
   f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.fw.le f.lower f.lifted
   (urD f.F f.slope (f.degree 0) f.quartic) f.quartic f.degree f.ord f.exactOrd
   (fun r=> (Finset.mem_filter.mp r.property).2.1)
   (fun r=> (Finset.mem_filter.mp r.property).2.2) au
  have ah:E.card<=2097152*(42*q):=by
   have aw:Fintype.card R<=2097152:=by
    rw[ab];exact (Finset.card_le_univ _).trans (le_of_eq BinaryLargeGap.index_card)
   exact exc.trans (Nat.mul_le_mul aw height)
  have ao: ∀ j a,((Q.coeff j).coeff a).natDegree<=658235200*q:=by
   intro j a;have:T+2483*H<=658235200*q:=by dsimp only[T,H];omega
   exact (zcap j a).trans this
  have ap:ubm Q wY<=42271897085:=by
   have h1:ubm Q wY+466*(regular f).card <=
     W+2483*(f.WF-1048574):=by simpa only[show wY-1=1048574 by decide] using wt
   exact usF f.WF (regular f).card (three f).card (ubm Q wY) y x ae h1
  have an: ∀ z∈S,z ∉ E->BCHKSSubstitutionVanish.triEval Q z (P z)=0:=by
   intro z hz he
   exact roots z he (P z) (Az z) (deg z hz) (aM z hz)
    (fun i=> by rw[udz];exact aj z hz i)
    (un6 f g y x (Az z) (aA z hz) (aa z hz) (am z hz))
  have av: ∀ z∈S,(ubm Q wY:ℤ) -
    (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
    2*(10198:ℤ)*((Az z).card-(A6430:ℤ))<=229492500:=by
   intro z hz
   have ar (i:I):
     (20396:ℤ)+2481*ucU.charge (f.k i) +
      (if i∈three f then (6540:ℤ) else 0) <=
      lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):=by
    have o:=ord i;have hk:=g i;have e (h:f.k i≠2):i ∉ regular f:=fun hr=> h (Finset.mem_filter.mp hr).2.1
    unfold resultantOrder ucC at o;unfold ucU.charge;rw[min_eq_left hk]
    interval_cases h:f.k i
    .have l:=e (by decide);simp[h,l,three] at o ⊢;omega
    .have l:=e (by decide);simp[h,l,three] at o ⊢;omega
    .by_cases hr:i∈regular f<;>simp[h,hr,three] at o ⊢<;>omega
    .have l:=e (by decide);simp[h,l,three] at o ⊢;omega
   have p:=Finset.sum_le_sum (fun i (_:i∈Az z)=> ar i)
   rw[Finset.sum_add_distrib,Finset.sum_add_distrib,<- Finset.sum_filter,
    Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr (aa z hz),
    Finset.sum_const,Finset.sum_const,<- Finset.mul_sum] at p
   simp only[nsmul_eq_mul] at p;have aC:=urQ f g (Az z);have aE:=al z hz;rw[<- aC] at aE;have aD:wY-1<=f.WF:=f.lower
   have aq:(ubm Q wY:ℤ)+466*((regular f).card:ℤ) <=
     (20390*A6430-1+466*((regular f).card:ℤ) +
      2*(235680-((f.WF-5242874:ℕ):ℤ))+6540*((three f).card:ℤ)) +
     2483*((f.WF:ℤ)-1048574):=by
    have:=Int.ofNat_le.mpr wt
    push_cast [Nat.cast_sub aD] at this
    rw[m,<- t,show ((wY-1:ℕ):ℤ)=1048574 by decide] at this
    linarith only[this]
   push_cast at p ⊢
   change _<=(229492500:ℤ);dsimp only[A6430] at aq ⊢;omega
  exact ⟨Q,E,qn,qd.trans (by decide),ah,ao,ap,an,av⟩
 .right
  exact usD q d (f.WF-5242874) (count f.k 0) (count f.k 1) (count f.k 3) c.card h3 ae n
end uAZB
end ProximityPrize.SubmissionBinaryLower.ueX
end
end UnitGroupOfGateMiddle41
section UnitBetaKernelZeroMiddleProfile
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.ZeroMiddle
open ubY ubQ uby
open scoped Classical
noncomputable def tax (D:ubN):ℕ:=(denominator (D.gj 2)).natDegree
noncomputable def exceptional (D:ubN):ℕ:=ucu.nativeExceptional D
noncomputable def finiteOnes (D:ubN):ℕ:=(uui D).card
lemma u0L (D:ubN):finiteOnes D<=D.n1:=by change (uui D).card<=_;unfold uui ubN.n1;apply Finset.card_le_card;intro i hi;exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2.1⟩
