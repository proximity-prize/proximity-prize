import ProximityPrize.SubmissionBinaryLower.CrossPlan431
set_option Elab.async false
set_option linter.all false
section UnitGroupOfExteriorGraphCapture6411
section
namespace ProximityPrize.SubmissionBinaryLower.uACy
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY LY)
open ubi ubw ucq ucZ
open ucK uck ucz udC ueF ueS
open ucb udR ucF uby
open uda ubY udo
open udH (udb AEF AOD)
open ucF (MG)
open udj (regular three)
open ueK (yY)
open ucg (count ueQ)
open ubx (A Tg)
open udD (VJ)
open ucu (VF sK)
open ucV (yN YJ)
open ucT.Weighted (Vi)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private def SI:UgZCore.SG:=
  ⟨6200,2600,1100,1550,350,17917,28317,30629379999,418372799,361350391,361459591,5936200000000000000,true,191271395150,3,
   ⟨true,1484,10830202733,181,97,427988,16419293192,27247398773,0,0⟩,⟨true,1484,10830202733,181,97,427988,16419293192,46286257946,0,0⟩,
   46595759,477990942522,2931022900,501209291992166150,6476269751671993893600,59062238823033376450,56326199402200,3811062102900,
   46567443,477584051308,2927642900,500782636097533543,6469225559547073167208,58980315032943481450,56248070704800,3805203437100,
   81944616000,415104864363150,81918911100,414943036959750,81890056000,414743216254850,92366802425,489104791669700,92276200374,488468537024202,116845471550,676353078219450,116738632749,675536824246452,132936943025,808923538149300,132782919022,807673826773658⟩
abbrev AA7:=SI.AA7
abbrev ACW:=SI.ACW
abbrev udx:=SI.udx
private theorem ASK:UgZCore.Cert SI:=
  ⟨ufc,ufa,(by decide+kernel),(by decide+kernel),(.inr (by decide+kernel)),by decide+kernel,RUp,RUo,RUn,RVE,RVD,RVi,RVh,RVu,RVt⟩
private theorem _aw:SI.checkAW 21513613275 2600 21508370400 2599 22924318399 (-2200) 900 (-1500)=true:=by decide+kernel
private theorem AKD:SI.checkRM 1 5 0 (-5013500048595869987614) 16826685965599133 41702689869705578 20849486407267978 (-19313306040499610) 383696288572650 (-1221300834477100)=true:=by decide+kernel
private theorem AKE:SI.checkRM 1 42 0 (-5013770559307540075400) 16826684242603742 41702961017127404 20849759689967204 (-19311457543951912) 382642281840000 (-1221409157264400)=true:=by decide+kernel
private theorem AKF:SI.checkRM 1 42 37 (-5014174216950137873300) 16826575919816442 41703236149127404 20850034821967204 (-19311570097951912) 382829871840000 (-1221192386629800)=true:=by decide+kernel
private theorem AKG:SI.checkRM 2 10 0 (-10027000083319050066456) 33653371884630823 83405379624001154 41698972756836154 (-38626612027550616) 767392576082700 (-2442601665574200)=true:=by decide+kernel
private theorem AKH:SI.checkRM 2 84 0 (-10027541104742390242028) 33653368438640041 83405921918844806 41699519322234606 (-38622915034455220) 765284562617400 (-2442818311148800)=true:=by decide+kernel
private theorem AKI:SI.checkRM 2 84 74 (-10028348420027585837828) 33653151793065441 83406472182844806 41700069586234606 (-38623140142455220) 765659742617400 (-2442384769879600)=true:=by decide+kernel
theorem AQ4 (q:ℕ) (hq:q=1\/q=2) (t n₀ LG Lc E MW:ℤ)
  (Sf:0<=n₀) (TI:0<=LG) (hv:0<=Lc) (he:0<=E) (hz:0<=MW)
  (Sk:t+2*(n₀+LG)<=531402) (ec:E+3*Lc<=289412)
  (Rl:1000*t+1317*(n₀+LG)<=322680000+1145*Lc) (upper:t<=428676) (ht:MW<=t)
  (row:298003*1000000<=1000000*t+2478426*n₀+1239127*LG-1147673*Lc-72576*MW+22780*E):
  udx q t n₀ LG Lc E MW:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 . apply UgZCore.AVy _aw;linarith only[Sf,TI,hv,he,hz,ec,Rl,upper,ht,Sk]
 . apply UgZCore.AVz _aw;linarith only[Sf,TI,hv,he,hz,ec,Rl,upper,ht,Sk]
 . rcases hq with rfl | rfl
   . rw [UgZCore.UH AKD];linarith only[row,Sf,TI,hv,he,hz,ec,ht,upper,Rl]
   . rw [UgZCore.UH AKG];linarith only[row,Sf,TI,hv,he,hz,ec,ht,upper,Rl]
 . rcases hq with rfl | rfl
   . rw [UgZCore.UH AKE];linarith only[row,Sf,TI,hv,he,hz,ec,ht,upper,Rl]
   . rw [UgZCore.UH AKH];linarith only[row,Sf,TI,hv,he,hz,ec,ht,upper,Rl]
 . rcases hq with rfl | rfl
   . rw [UgZCore.UH AKF];linarith only[row,Sf,TI,hv,he,hz,ec,ht,upper,Rl]
   . rw [UgZCore.UH AKI];linarith only[row,Sf,TI,hv,he,hz,ec,ht,upper,Rl]
theorem ugZ {Kc Kl:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model Kc Kl q) (Wv:ANY f)
  (US:∀ i,f.k i<=3) (hi:f.WF<=5671550) (n3:(three f).card<=96471)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native:∀ z∈S,Nonempty (yK f z (P z) (Az z)))
  (O1:∀ z∈S,VJ f.WF f.k (Az z)<82995)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (VF f) d.natDegree):
  AFe Kc Kl q S P Az (5936200000000000000*q+2097152*(42*q)):=UgZ7VCore.ugZ ASK rfl rfl hq f Wv US hi n3 d red S P Az native O1 pass
end ProximityPrize.SubmissionBinaryLower.uACy
section
open Polynomial
namespace ProximityPrize.SubmissionBinaryLower.uda
open ubi ubw ucq ucK
open umc up3 ucT.Weighted ucV
open scoped Classical BigOperators
variable {K:Type} [Field K] [CharP K 2] {I:Type*} [DecidableEq I]
local notation "Tri" => Nd (Polynomial K)
local notation (priority := high) "X" => Polynomial.X
noncomputable def umZ:K[X]→+*Tri:=C.comp (Polynomial.mapRingHom C)
theorem Sx3 {p:K[X]} (hn:p≠0):umZ p≠0:=
 C_ne_zero.mpr ((Polynomial.map_ne_zero_iff C_injective).mpr hn)
theorem Sxs (p:K[X]) (hn:p≠0) (w:ℕ):
  Vi (umZ p) w=p.natDegree:=by
 rw[show umZ p=C (p.map C) from rfl,Ifo]
 .exact natDegree_map_eq_of_injective C_injective p
 .exact (Polynomial.map_ne_zero_iff C_injective).mpr hn
theorem M5S (p:K[X]) (z:K) (P:K[X]):
  BCHKSSubstitutionVanish.triEval (umZ p) z P=p:=by
 rw[<-uiw.HB4]
 have h:(evalRingHom z).comp C=RingHom.id K:=by ext c;simp
 simp[umZ,uiw.EV8,Polynomial.map_map,h]
theorem Sx2 (p:K[X]) {a:K} (away:p.eval a≠0) (y:K[X]):
  YJ (umZ p) a y=0:=by
 have ev:yN (umZ p) a=C (C (p.eval a)):=by
  simp[yN,umZ,eval_map,eval₂_at_apply]
 have ne:yN (umZ p) a≠0:=by rw[ev];simpa using away
 exact Nat.eq_zero_of_le_zero ((Jof a y ne).trans_eq (natDegree_C _))
theorem MwD (p:K[X]) (a:K) (away:p.eval a≠0):
  IsCoprime ((X:K[X])-C a) p:=by
 apply (irreducible_X_sub_C a).coprime_iff_not_dvd.mpr
 exact fun h=>away (dvd_iff_isRoot.mp h)
theorem SCw (p:K[X]) (pn:p≠0) (x:I↪K) (S:Finset I)
  (b n w Kw AAq:ℕ) (away:∀ i,p.eval (x i)≠0) (Q:Tri) (qn:Q≠0)
  (Jfm:A1h x S b∣Q) (K2:umZ (p^n)∣Q)
  (qw:Vi Q w<=Kw+n*p.natDegree)
  (qz:∀ j a,((Q.coeff j).coeff a).natDegree<=AAq):
  ∃ U:Tri,U≠0/\Q=A1h x S b*umZ (p^n)*U/\
   U.natDegree<=Q.natDegree/\Vi U w+2*b*S.card<=Kw/\
   (∀ j a,((U.coeff j).coeff a).natDegree<=AAq)/\
   (∀ i (y:K[X]),YJ Q (x i) y<=(if i∈S then 2*b else 0)+YJ U (x i) y)/\
   ∀ (z:K) (P:K[X]),BCHKSSubstitutionVanish.triEval Q z P=0->BCHKSSubstitutionVanish.triEval U z P=0:=by
 classical
 have co:IsCoprime (A1h x S b) (umZ (p^n)):=by
  apply IsCoprime.prod_left
  intro i hi
  have h:=((MwD p (x i) (away i)).pow (m:=2*b) (n:=n)).map umZ
  simpa [umZ,AQS] using h
 obtain ⟨U,eq⟩:=co.mul_dvd Jfm K2
 have un:U≠0:=fun h=>qn (by rw[eq,h,mul_zero])
 have en:=Sx3 (pow_ne_zero n pn)
 have ln:=Dn2 x S b
 have both:=mul_ne_zero ln en
 refine ⟨U,un,eq,?_,?_,u8K Q _ U qn eq _ qz,?_,?_⟩
 .rw[eq,natDegree_mul both un];omega
 .rw[eq,uwM _ _ _ both un,uwM _ _ _ ln en,
   FW5,Sxs _ (pow_ne_zero n pn),natDegree_pow] at qw
  omega
 .intro i y
  rw[eq,u7g both un,u7g ln en,Sx2 (p^n) (by simpa using pow_ne_zero n (away i)) y,add_zero]
  exact Nat.add_le_add_right (ord_le x S b i y) _
 .intro z P root
  rw[eq,uiw.u89,uiw.u89,M5S] at root
  exact (mul_eq_zero.mp root).resolve_left (mul_ne_zero (FFA x S b z P) (pow_ne_zero n pn))
theorem SfQ [Fintype I] (x:I↪K) (p Q:K[X]) (pn:p≠0)
  (away:∀ i,p.eval (x i)≠0) (n:ℕ) (m:I->ℕ)
  (yL:∀ i,(X-C (x i))^(m i)∣Q) (extra:p^n∣Q)
  (budget:Q.natDegree<(∑ i,m i)+n*p.natDegree):Q=0:=by
 classical
 obtain ⟨U,eq⟩:=extra
 by_contra qn
 have un:U≠0:=fun h=>qn (by rw[eq,h,mul_zero])
 have AwS (i:I):(X-C (x i))^(m i)∣U:=by
  have h:=(MwD p (x i) (away i)).pow (m:=m i) (n:=n)
  apply h.dvd_of_dvd_mul_left
  exact eq ▸ yL i
 rw[eq,natDegree_mul (pow_ne_zero n pn) un,natDegree_pow] at budget
 exact un (ueP.HC1 x U m AwS (by omega))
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
theorem SKx (F G:Wa (Polynomial K)) (rho:K[X]) (z:K)
  (P:K[X]) (s n:ℕ) (hf:F.natDegree<=1) (hg:G.natDegree<=s)
  (onF:ABm (ZG F z) P=0)
  (un:IsCoprime rho (((ZG F z).coeff 1).eval P))
  (div:umZ (rho^n)∣resultant F G 1 s):
  rho^n∣ABm (ZG G z) P:=by
 obtain ⟨v,hv⟩:=div
 let φ:=Polynomial.mapRingHom (Polynomial.mapRingHom (evalRingHom z))
 have h:=congrArg (fun Q=>(φ Q).eval P) hv
 have Gcf:(φ (resultant F G 1 s)).eval P=
   ((ZG F z).coeff 1).eval P^s*ABm (ZG G z) P:=by
  rw[<-Polynomial.resultant_map_map F G 1 s φ]
  exact ul7.uzM (ZG F z) (ZG G z) P s
   (natDegree_map_le.trans hf) (natDegree_map_le.trans hg) onF
 change (φ (resultant F G 1 s)).eval P=(φ (umZ (rho^n)*v)).eval P at h
 rw[Gcf,map_mul,eval_mul] at h
 change _=BCHKSSubstitutionVanish.triEval (umZ (rho^n)) z P*_ at h
 rw[M5S] at h
 exact un.pow.dvd_of_dvd_mul_left ⟨_,h⟩
theorem Rk1 {w W WF s q T H J:ℕ}
  (hw:1<w) (hs:1<=s)
  (x:I↪K) (y:I->K[X]) (reg:R->I) (ex:E->I)
  (k m b:I->ℕ) (br regularPrimary:R->ℕ) (be er:E->ℕ)
  (Ya:∀ i,b i≠0 ->
   (∃ r:R,reg r=i/\br r=b i)\/(∃ r:E,ex r=i/\be r=b i))
  (fc:UK w WF 1->K[X]) (F:Wa (Polynomial K))
  (heq:F=∑ e,cC (fc e)*ucS e.1) (height:UT q F<=H)
  (irr:Irreducible F) (slope:F.natDegree=1) (inv:ADM F=0)
  (Uu:(F.coeff 1).natDegree=4)
  (ord:∀ i,AHM (localized (x i) (y i) fc) (k i))
  (FEz:∀ r,2*regularPrimary r+3*s<=ALw (m (reg r)) (k (reg r)) s)
  (CWo:∀ r,A3P (x (reg r)) (y (reg r)) (F.coeff 1)=
   monomial 4 (und.Uu F (x (reg r))))
  (AsA:∀ r,yN (F.coeff 1) (x (reg r))≠0)
  (u:Ajn K w W s q T) (v:Aux K m k s 1 q T H)
  (rho:K[X]) (pn:rho≠0) (away:∀ i,rho.eval (x i)≠0) (extra:ℕ)
  (K2:umZ (rho^extra)∣resultant F (source q T u) 1 s)
  (proper:resultant F (source q T u) 1 s≠0)
  (AjB:(resultant F (source q T u) 1 s).natDegree<=J+4*s)
  (ABd:∀ i,AHM (localized (x i) (y i) (decode (width q T) u)-
    localized (x i) (y i) fc*Ayv (decode (A4u q (T-H)) (v i))) (m i))
  (Buh:∀ r,∀ l<br r,∀ j,2*regularPrimary r+3*s<=2*l+j->j<=J+4*s ->
   ((ubo.phi F (x (reg r)) (y (reg r)) u).coeff j).coeff (2*l)=0)
  (L:E->AEG K)
  (BTn:∀ r,(localized (x (ex r)) (y (ex r)) fc).coeff 0=
   (X:AEG K)^(er r)*L r)
  (CWg:∀ r,BW5 (localized (x (ex r)) (y (ex r)) fc)
   ((X:AEG K)^(er r)) (L r) (be r) (ug8.A4t (x (ex r)) (y (ex r)) u)):
  ∃ AkO:Finset K,AkO.card<=Fintype.card R*H/\
   (∀ j a,(((resultant F (source q T u) 1 s).coeff j).coeff a).natDegree<=T+s*H)/\
   (∀ i,Asn (resultant F (source q T u) 1 s) (x i) (y i) (ALw (m i) (k i) s))/\
   ∀ z∉AkO,∀ P:K[X],P.natDegree<=w->ABm (ZG F z) P=0 ->
    IsCoprime rho (((ZG F z).coeff 1).eval P) ->
    W<(∑ i,if P.eval (x i)=(y i).eval z then 2*m i else 2*b i)+extra*rho.natDegree ->
    triEval (resultant F (source q T u) 1 s) z P=0:=by
 classical
 let G:=source q T u
 let Q:=resultant F G 1 s
 have hw0:0<w:=by omega
 obtain ⟨Gi,Gs,Gw,Gz⟩:=unI hw0 u
 have Cjl:F.coeff 1≠0:=by rw[<-slope,coeff_natDegree];exact leadingCoeff_ne_zero.mpr irr.ne_zero
 have BSt (i:I):Asn Q (x i) (y i) (ALw (m i) (k i) s):=by
  change Asn (resultant F G 1 s) (x i) (y i) _
  rw[heq]
  have p:=u2Y hw0 hs (x i) (y i) fc (decode (width q T) u)
   (decode (A4u q (T-H)) (v i)) (heq ▸ Cjl) (ord i) (ABd i)
  simpa only [G,source,ALw] using p
 have regOrd (r:R):Asn Q (x (reg r)) (y (reg r)) (2*regularPrimary r+3*s):=by
  intro a j small
  exact BSt (reg r) a j (small.trans_le (FEz r))
 obtain ⟨AkO,count,safe⟩:=u1O.AkO F q H height
  (fun r:R=>x (reg r)) Finset.univ
  (fun r _=>u1O.GBb F _ _ (AsA r) (CWo r))
 have loc (r:R):C ((X:(Polynomial K)[X])-C (C (x (reg r))))^(2*br r)∣Q:=by
  apply ut1.u5O F G (x (reg r)) (y (reg r)) (regularPrimary r) (br r) s J
   slope.le Gs inv Gi _ AjB (regOrd r) (Buh r)
  rintro ⟨a,h⟩
  exact AsA r (by simp[yN,h])
 have BCL (j a:ℕ):((Q.coeff j).coeff a).natDegree<=T+s*H:=by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  by_contra ne
  have h:=ubo.uv9 F G q H T s height Gz a j n ne
  simp only[Nat.zero_mul,Nat.zero_add,Nat.one_mul] at h
  omega
 refine ⟨AkO,by simpa only [Finset.card_univ] using count,BCL,BSt,?_⟩
 intro z hz P pd onF units load
 let n (i:I):=if P.eval (x i)=(y i).eval z then 2*m i else 2*b i
 have pow (i:I):(X-C (x i))^(n i)∣ABm (ZG G z) P:=by
  by_cases h:P.eval (x i)=(y i).eval z
  .simp only[n,ite_eq_left h]
   exact urK.A6W (x i) (y i) z P fc (decode (width q T) u)
    (Ayv (decode (A4u q (T-H)) (v i))) (m i) (ABd i) (heq ▸ onF) h
  simp only[n,ite_eq_right h]
  by_cases d:b i=0
  .simp[d]
  rcases Ya i d with ⟨r,hr,dR⟩|⟨r,hr,dE⟩
  .have dep:br r=b (reg r):=dR.trans (congrArg b hr).symm
   rw[<-hr,<-dep]
   exact und.GBd F G (x (reg r)) (y (reg r)) z P s (br r)
    slope.le Gs onF (CWo r) (safe z hz r (Finset.mem_univ _)) (hr.symm ▸ h) (loc r)
  .have dep:be r=b (ex r):=dE.trans (congrArg b hr).symm
   rw[<-hr,<-dep]
   exact u9N.GBT (x (ex r)) (y (ex r)) z P fc (decode (width q T) u)
    (er r) (be r) (L r) (BTn r) (CWg r) (heq ▸ onF) (hr.symm ▸ h)
 have dG:=uy6 w W hw.le (ZG G z) P pd
  (urK.uzR w W G Gw z)
 have Lw:=SKx F G rho z P s extra slope.le Gs onF units K2
 letI:=Classical.decEq I
 have Adi:=SfQ x rho _ pn away extra n pow Lw (dG.trans_lt load)
 exact uxP F G 1 s slope.le Gs (by omega) z P onF Adi
theorem Rk0 {w W WF s q T H J:ℕ}
  (hw:1<w) (hs:1<=s)
  (x:I↪K) (y:I->K[X]) (reg:R->I) (ex:E->I)
  (k m b:I->ℕ) (br:R->ℕ) (be er:E->ℕ)
  (Ya:∀ i,b i≠0 ->
   (∃ r:R,reg r=i/\br r=b i)\/(∃ r:E,ex r=i/\be r=b i))
  (fc:UK w WF 1->K[X]) (F:Wa (Polynomial K))
  (heq:F=∑ e,cC (fc e)*ucS e.1) (height:UT q F<=H)
  (irr:Irreducible F) (slope:F.natDegree=1) (inv:ADM F=0)
  (Uu:(F.coeff 1).natDegree=4)
  (ord:∀ i,AHM (localized (x i) (y i) fc) (k i))
  (AsU:∀ r,k (reg r)=2)
  (AsA:∀ r,yN (F.coeff 1) (x (reg r))≠0)
  (u:Ajn K w W s q T) (v:Aux K m k s 1 q T H)
  (rho:K[X]) (pn:rho≠0) (away:∀ i,rho.eval (x i)≠0) (extra:ℕ)
  (K2:umZ (rho^extra)∣resultant F (source q T u) 1 s)
  (proper:resultant F (source q T u) 1 s≠0)
  (AjB:(resultant F (source q T u) 1 s).natDegree<=J+4*s)
  (ABd:∀ i,AHM (localized (x i) (y i) (decode (width q T) u)-
    localized (x i) (y i) fc*Ayv (decode (A4u q (T-H)) (v i))) (m i))
  (Buh:∀ r,∀ l<br r,∀ j,2*m (reg r)+3*s<=2*l+j->j<=J+4*s ->
   ((ubo.phi F (x (reg r)) (y (reg r)) u).coeff j).coeff (2*l)=0)
  (L:E->AEG K)
  (BTn:∀ r,(localized (x (ex r)) (y (ex r)) fc).coeff 0=
   (X:AEG K)^(er r)*L r)
  (CWg:∀ r,BW5 (localized (x (ex r)) (y (ex r)) fc)
   ((X:AEG K)^(er r)) (L r) (be r) (ug8.A4t (x (ex r)) (y (ex r)) u)):
  ∃ AkO:Finset K,AkO.card<=Fintype.card R*H/\
   (∀ j a,(((resultant F (source q T u) 1 s).coeff j).coeff a).natDegree<=T+s*H)/\
   (∀ i,Asn (resultant F (source q T u) 1 s) (x i) (y i) (ALw (m i) (k i) s))/\
   ∀ z∉AkO,∀ P:K[X],P.natDegree<=w->ABm (ZG F z) P=0 ->
    IsCoprime rho (((ZG F z).coeff 1).eval P) ->
    W<(∑ i,if P.eval (x i)=(y i).eval z then 2*m i else 2*b i)+extra*rho.natDegree ->
    triEval (resultant F (source q T u) 1 s) z P=0:=by
 have hw0:0<w:=by omega
 have FEz (r:R):2*m (reg r)+3*s<=ALw (m (reg r)) (k (reg r)) s:=by
  rw[AsU r]
  simp only[ALw,show (2:ℕ)≠0 by decide,ite_eq_right,ite_false,show (2*2-1:ℕ)=3 from rfl,Nat.mul_comm s 3,le_refl]
 have CWo (r:R):A3P (x (reg r)) (y (reg r)) (F.coeff 1)=
   monomial 4 (und.Uu F (x (reg r))):=by
  have h:=ord (reg r)
  rw[AsU r] at h
  simpa only [und.top F _ _ Uu.le] using
   u9P.form hw0 (x (reg r)) (y (reg r)) fc F heq h slope inv Uu.le
 exact Rk1 hw hs x y reg ex k m b br (fun r=>m (reg r)) be er Ya
  fc F heq height irr slope inv Uu ord FEz CWo AsA
  u v rho pn away extra K2 proper AjB ABd Buh L BTn CWg
end ProximityPrize.SubmissionBinaryLower.uda
namespace ProximityPrize.SubmissionBinaryLower.ujV
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl ubi ubw ucn
open ubY ubY.Mt udk ucD
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
theorem ICs (D:Mt) (mid:D.gj 1=0):
  D.f1=C (D.gj 2)*X^4+C (D.gj 0):=by
 rw[D.umE,Fin.sum_univ_three]
 norm_num[mid,add_comm]
private theorem PL (D:Mt) (mid:D.gj 1=0) (x y:K):
  VZ x y D.f1=C ((D.gj 2).comp (C x+X))*X^4+
   C ((D.gj 2*(C y)^4+D.gj 0).comp (C x+X)):=by
 have t:(C (C y)+X:Nd K)^4=(C (C y))^4+X^4:=by
  rw[show (4:ℕ)=2*2 by decide,pow_mul,add_pow_char _ _ 2,add_pow_char _ _ 2,<-pow_mul,<-pow_mul]
 rw[ICs D mid,uwC,ukZ,B05,uoE,C6E,t,
  B05,mul_add]
 simp only[<-map_pow,<-map_mul,add_comp,mul_comp,C_comp]
 rw[map_add]
 ring
theorem u2U (D:Mt) (mid:D.gj 1=0) (i:I):
  (X-C (BinaryIRSProfile.domain i))^(2*D.k i-1)∣D.gj 2*(C (D.y i))^4+D.gj 0:=by
 apply uum
 intro n hn
 have h:=(D.unm i).2 n 0 (by omega)
 change ((VZ (BinaryIRSProfile.domain i) (D.y i) D.f1).coeff 0).coeff n=0 at h
 rw[PL D mid] at h
 simpa only [coeff_add,coeff_C_mul_X_pow,if_neg (by decide:(0:ℕ)≠4),
  zero_add,coeff_C,ite_true] using h
theorem SSp (D:Mt) (mid:D.gj 1=0)
  (load:2*(D.Mg+1-5*wY)+2097152+(D.Mg+1-wY)<
   4*((Finset.univ:Finset I).filter fun i=>2<=D.k i).card):
  ∃ κ:K[X],hasseDeriv 2 LY=κ*LY.derivative/\op (D.gj 2) κ (LY*D.gj 0)=0:=by
 obtain ⟨κ,kd,rel⟩:=ucP.u7l
 refine ⟨κ,rel,?_⟩
 apply SUM BinaryIRSProfile.domain D.y
  ((Finset.univ:Finset I).filter fun i=>2<=D.k i) (D.gj 2) (D.gj 0) LY κ rel kd
 .intro i hi
  have k:=(Finset.mem_filter.mp hi).2
  exact (pow_dvd_pow _ (by omega:3<=2*D.k i-1)).trans (u2U D mid i)
 .intro i _
  exact ucP.ujw i
 .have a:=D.uh3 2
  have c:=D.uh3 0
  have M:=ucP.udu
  have da:(D.gj 2).natDegree<=D.Mg+1-5*wY:=a
  have dc:(D.gj 0).natDegree<=D.Mg+1-wY:=c
  omega
end ProximityPrize.SubmissionBinaryLower.ujV
namespace ProximityPrize.SubmissionBinaryLower.uqc
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY N LY)
open ubi ubw ucn
open ubY ubY.Mt ubY.Ra
open ucP ucB ueD ujV
open ubQ (uj9 ujo)
open ucu (sK)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 5000
local notation (priority := high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
private theorem K4 {R:Type*} [CommRing R] [CharP R 2] (u v:R):
  (u+v)^4=u^4+v^4:=by
 rw[show (4:ℕ)=2*2 by decide,pow_mul,add_pow_char _ _ 2,add_pow_char _ _ 2,
  <-pow_mul,<-pow_mul]
theorem ur4 {R:Type*} [CommRing R] [CharP R 2] (p:R[X]):
  (p^2).derivative=0:=by
 have h2:((2:ℕ):R)=0:=CharP.cast_eq_zero R 2
 rw[derivative_pow,h2,map_zero,zero_mul,zero_mul]
theorem G1B {R:Type*} [CommRing R] [CharP R 2] (p:R[X]):
  (p^4).derivative=0:=by
 rw[show (4:ℕ)=2*2 by decide,pow_mul]
 exact ur4 _
private theorem K3 {D:Mt} (S:Ra D):
  S.p.comp (X^2)≠0:=
 fun z=>S.hp ((uhb _).mp z)
private theorem P7 {D:Mt} (S:Ra D)
  (mid:D.gj 1=0):
  S.M21=0/\S.M10=0:=by
 have dn:S.p.comp (X^2)≠0:=K3 S
 obtain ⟨ab,_,bc⟩:=uuj S
 rw[mid,mul_zero,derivative_zero] at ab
 rw[mid,zero_mul,derivative_zero] at bc
 exact ⟨(uhb _).mp ((mul_eq_zero.mp ab.symm).resolve_left dn),
  (uhb _).mp ((mul_eq_zero.mp bc.symm).resolve_left dn)⟩
private theorem P8 {D:Mt} (S:Ra D)
  (mid:D.gj 1=0):
  D.Pj 1=0/\D.Bj 1=0:=by
 have hb:D.Bj 1=0:=by
  have h:=ulj D 1
  rw[mid,derivative_zero] at h
  exact (uhb _).mp h.symm
 have hp:D.Pj 1=0:=by
  have h:=uk2 S 1
  rw[mid,zero_mul,derivative_zero] at h
  exact (uhb _).mp ((mul_eq_zero.mp h.symm).resolve_left (K3 S))
 exact ⟨hp,hb⟩
theorem uoi {D:Mt} (S:Ra D)
  (mid:D.gj 1=0) (y:K):
  let a:=D.gj 2
  let XP:=D.gj 0+a*C (y^4)
  let B:=(D.AlS y 2).comp (X^2)
  let L₀:=(D.AlS y 0).comp (X^2)
  let W:=(a*D.gj 0).derivative
  let δ:=S.p.comp (X^2)
  let U:=S.M20.comp (X^2)
  W=δ*U/\
  (a*XP).derivative=W/\
  W≠0/\
  XP≠0/\
  a*L₀+XP*B=(S.R+C y*δ)*U/\
  D.APd=a*(a*L₀+XP*B)^4+XP*W^4:=by
 dsimp only
 set a:=D.gj 2
 set c:=D.gj 0
 set XP:=c+a*C (y^4)
 set B:=(D.AlS y 2).comp (X^2)
 set L₀:=(D.AlS y 0).comp (X^2)
 set W:=(a*c).derivative
 set δ:=S.p.comp (X^2)
 set U:=S.M20.comp (X^2)
 have dn:δ≠0:=K3 S
 have hW:W=δ*U:=(uuj S).2.1
 have hAC:(a*XP).derivative=W:=by
  have h1:a*XP=a*c+a^2*C (y^4):=by dsimp[XP];ring
  have h2:(a^2*C (y^4)).derivative=0:=by
   rw[derivative_mul,ur4,derivative_C,zero_mul,mul_zero,add_zero]
  rw[h1,derivative_add,h2,add_zero]
 obtain ⟨EzV,Gpq⟩:=P7 S mid
 have Si:S.Q2=S.M20^2:=by
  unfold Ra.Q2
  rw[EzV,Gpq,mul_zero,add_zero]
 have L5:D.APd=S.H1*U^4:=by
  rw[S.H91,Si,pow_comp]
  dsimp[U]
  ring
 have Py:U≠0:=by
  intro z
  apply D.CLi
  rw[L5,z,zero_pow (by decide),mul_zero]
 have hWn:W≠0:=by
  rw[hW]
  exact mul_ne_zero dn Py
 have hCn:XP≠0:=by
  intro z
  apply hWn
  rw[<-hAC,z,mul_zero,derivative_zero]
 obtain ⟨hP1,hB1⟩:=P8 S mid
 have hB:B=(D.Pj 2).comp (X^2)+C y*a.derivative:=by
  dsimp[B,a]
  unfold Mt.AlS Mt.Bsh
  simp only[Fin.val_two,add_comp,mul_comp,C_comp,<-ulj D 2]
 have K9:XP.derivative=c.derivative+C (y^4)*a.derivative:=by
  dsimp[XP]
  rw[derivative_add,derivative_mul,derivative_C,mul_zero,add_zero]
  ring
 have hL:L₀=(D.Pj 0).comp (X^2)+C (y^4)*(D.Pj 2).comp (X^2)+
   C y*XP.derivative:=by
  dsimp[L₀]
  rw[K9]
  unfold Mt.AlS Mt.Bsh
  simp only[Fin.val_zero,hP1,hB1,mul_zero,add_zero,add_comp,mul_comp,C_comp,
   <-ulj D 0,<-ulj D 2]
  dsimp[a,c]
 have L6:a*L₀+XP*B=(S.R+C y*δ)*U:=by
  apply mul_left_cancel₀ dn
  have hP0:δ*(D.Pj 0).comp (X^2)=c.derivative*S.R+c*S.R.derivative:=by
   have h:=uk2 S 0
   rw[derivative_mul] at h
   exact h.symm
  have hP2:δ*(D.Pj 2).comp (X^2)=a.derivative*S.R+a*S.R.derivative:=by
   have h:=uk2 S 2
   rw[derivative_mul] at h
   exact h.symm
  have B1V:δ*U=a.derivative*XP+a*XP.derivative:=by
   rw[<-hW,<-hAC,derivative_mul]
  have N4:δ*L₀=XP.derivative*S.R+XP*S.R.derivative+C y*δ*XP.derivative:=by
   rw[hL]
   have hmul:δ*((D.Pj 0).comp (X^2)+C (y^4)*(D.Pj 2).comp (X^2)+
     C y*XP.derivative)=
     (δ*(D.Pj 0).comp (X^2))+C (y^4)*(δ*(D.Pj 2).comp (X^2))+
     C y*δ*XP.derivative:=by ring
   rw[hmul,hP0,hP2,K9]
   dsimp[XP]
   ring
  have N2:δ*B=a.derivative*S.R+a*S.R.derivative+C y*δ*a.derivative:=by
   rw[hB]
   have hmul:δ*((D.Pj 2).comp (X^2)+C y*a.derivative)=
     (δ*(D.Pj 2).comp (X^2))+C y*δ*a.derivative:=by ring
   rw[hmul,hP2]
  have Ed6:δ*(a*L₀+XP*B)=a*(δ*L₀)+XP*(δ*B):=by ring
  have C1L:δ*((S.R+C y*δ)*U)=(S.R+C y*δ)*(δ*U):=by ring
  rw[Ed6,C1L,N4,N2,B1V]
  have h2:(2:K[X])=0:=CharP.cast_eq_zero _ 2
  linear_combination h2*(a*XP*S.R.derivative)
 have Pe:S.H1=a*(S.R+C y*δ)^4+XP*δ^4:=by
  unfold Ra.H1
  rw[mid,mul_zero,add_zero,K4,mul_pow,<-map_pow]
  dsimp[XP,δ,a,c]
  have h2:(2:K[X])=0:=CharP.cast_eq_zero _ 2
  linear_combination -h2*(a*C (y^4)*δ^4)
 have D7H:D.APd=a*(a*L₀+XP*B)^4+XP*W^4:=by
  rw[L5,Pe,L6,hW]
  ring
 exact ⟨hW,hAC,hWn,hCn,L6,D7H⟩
theorem u9L {D:Mt} (S:Ra D)
  (mid:D.gj 1=0) (R T:E)
  (normal:(D.f1.map KT).eval (iV S)/KT (D.gj 2)=
   (KT LY)^3*R^4+(KT LY)^4*T^4):
  ∃ (μ:K) (d r:K[X]),μ≠0/\d≠0/\r≠0/\
   (D.gj 2*D.gj 0).derivative*d^4=C μ*(D.gj 2)^2*LY^2*r^4/\
   ∀ y:K,∃ APg v:K[X],APg≠0/\
    C μ*(D.gj 2*(D.gj 0+D.gj 2*C (y^4))*APg^4)=
     (D.gj 2*D.gj 0).derivative*LY*APg^4+C μ*((D.gj 2)^2*v^4):=by
 set a:=D.gj 2
 set c:=D.gj 0
 set δ:=S.p.comp (X^2)
 set M:=LY
 set W:=(a*c).derivative
 have hWn:W≠0:=(uoi S mid 0).2.2.1
 have dn:δ≠0:=K3 S
 have an:a≠0:=D.ucc
 obtain ⟨rN,rD,hrD,hR⟩:=IsFractionRing.div_surjective (A:=K[X]) R
 obtain ⟨tN,tD,htD,hT⟩:=IsFractionRing.div_surjective (A:=K[X]) T
 have K7:rD≠0:=nonZeroDivisors.ne_zero hrD
 have K8:tD≠0:=nonZeroDivisors.ne_zero htD
 set d:=rD*tD
 set r':=rN*tD
 set t':=tN*rD
 have hdn:d≠0:=mul_ne_zero K7 K8
 have inj:Function.Injective KT:=IsFractionRing.injective K[X] E
 have nz (p:K[X]) (hp:p≠0):KT p≠0:=
  fun h=>hp (inj (h.trans (map_zero KT).symm))
 have hR':R=KT r'/KT d:=by
  rw[<-hR]
  dsimp[r',d]
  rw[map_mul,map_mul]
  have h1:=nz rD K7
  have h2:=nz tD K8
  field_simp
 have Pq:T=KT t'/KT d:=by
  rw[<-hT]
  dsimp[t',d]
  rw[map_mul,map_mul]
  have h1:=nz rD K7
  have h2:=nz tD K8
  field_simp
 have MT:(D.f1.map KT).eval (iV S)=
   KT a*(KT S.R/KT δ)^4+KT c:=by
  rw[(unF S).1]
  simp only[Uu,eval_add,eval_mul,eval_C,eval_pow,eval_X,mid,map_zero,zero_mul,
   add_zero]
  rfl
 rw[MT,hR',Pq] at normal
 have Lg:KT (a*c*(δ*d)^4+a^2*(S.R*d)^4)=
   KT (a^2*M^3*(r'*δ)^4+a^2*M^4*(t'*δ)^4):=by
  have han:=nz a an
  have Q3:=nz d hdn
  have Q4:=nz δ dn
  simp only[map_add,map_mul,map_pow]
  field_simp at normal
  linear_combination KT a*normal
 have Kj:a*c*(δ*d)^4+a^2*(S.R*d)^4=
   a^2*M^3*(r'*δ)^4+a^2*M^4*(t'*δ)^4:=
  inj Lg
 have K5:=congrArg Polynomial.derivative Kj
 have Pn:(M^3).derivative=M^2*M.derivative:=by
  rw[show M^3=M^2*M by ring,derivative_mul,ur4 M,zero_mul,zero_add]
 simp only[derivative_add,derivative_mul,G1B,ur4,
  Pn,mul_zero,zero_mul,add_zero,zero_add] at K5
 obtain ⟨hMd,hμn,_⟩:=ucP.ue4
 rw[hMd] at K5
 have Mp:W=a.derivative*c+a*c.derivative:=derivative_mul
 have Lo:δ^4*(W*d^4)=δ^4*(C (LY.coeff 1)*a^2*M^2*r'^4):=by
  rw[Mp]
  linear_combination K5
 have hEq:W*d^4=C (LY.coeff 1)*a^2*M^2*r'^4:=
  mul_left_cancel₀ (pow_ne_zero 4 dn) Lo
 have N1:r'≠0:=by
  intro z
  have h0:W*d^4=0:=by rw[hEq,z,zero_pow (by decide),mul_zero]
  exact mul_ne_zero hWn (pow_ne_zero 4 hdn) h0
 refine ⟨LY.coeff 1,d,r',hμn,hdn,N1,hEq,?_⟩
 intro y
 refine ⟨δ*d,S.R*d+M*(t'*δ)+C y*(δ*d),mul_ne_zero dn hdn,?_⟩
 have hh:=eq_sub_of_add_eq Kj
 rw[CharTwo.sub_eq_add] at hh
 change C (LY.coeff 1)*(a*(c+a*C (y^4))*(δ*d)^4)=
   W*M*(δ*d)^4+_
 rw[mul_add a c,add_mul,hh,K4,K4,map_pow]
 linear_combination -(M*δ^4)*hEq
theorem SfM {D:Mt} (S:Ra D)
  (mid:D.gj 1=0) (R T:E)
  (normal:(D.f1.map KT).eval (iV S)/KT (D.gj 2)=
   (KT LY)^3*R^4+(KT LY)^4*T^4):
  ∃ (μ:K) (d r:K[X]),μ≠0/\d≠0/\r≠0/\
   (D.gj 2*D.gj 0).derivative*d^4=C μ*(D.gj 2)^2*LY^2*r^4:=by
 obtain ⟨μ,d,r,hμ,hd,hr,h,_⟩:=u9L S mid R T normal
 exact ⟨μ,d,r,hμ,hd,hr,h⟩
section PolyHelpers
variable {F:Type*} [Field F]
theorem uiK (p:F[X]) (hp:p≠0) (x:F) (n:ℕ):
  (p^n).rootMultiplicity x=n*p.rootMultiplicity x:=by
 induction n with
 | zero=>simp
 | succ n ih=>
  rw[pow_succ,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero n hp) hp),ih,
   Nat.succ_mul]
theorem M3h (p:F[X]) (x:F) (hp':p.derivative≠0):
  p.rootMultiplicity x-1<=p.derivative.rootMultiplicity x:=by
 set k:=p.rootMultiplicity x with hk
 by_cases h0:k=0
 .omega
 .have AuL:(X-C x)^k∣p:=hk ▸ pow_rootMultiplicity_dvd p x
  rcases AuL with ⟨q,hq⟩
  have BUH:(X-C x)^k=(X-C x)^(k-1)*(X-C x):=by
   conv_lhs=>rw[<-Nat.sub_add_cancel (Nat.pos_of_ne_zero h0),pow_succ]
  have BIj:(X-C x)^(k-1)∣p.derivative:=by
   rw[hq,derivative_mul,derivative_pow]
   refine dvd_add ?_ ?_
   .refine ⟨C (k:F)*(X-C x).derivative*q,?_⟩
    ring
   .rw[BUH]
    exact ⟨(X-C x)*q.derivative,by ring⟩
  exact (Polynomial.le_rootMultiplicity_iff hp').mpr BIj
theorem JrT (p:F[X]) (x:F)
  (hp:p≠0) (h1:p.rootMultiplicity x=1):
  p.derivative.rootMultiplicity x=0:=by
 have AuL:(X-C x)^1∣p:=h1 ▸ pow_rootMultiplicity_dvd p x
 rw[pow_one] at AuL
 rcases AuL with ⟨q,hq⟩
 have hqn:q.eval x≠0:=by
  intro hqz
  have Iud:X-C x∣q:=dvd_iff_isRoot.mpr hqz
  have h2:(X-C x)^2∣p:=by
   rw[hq,sq]
   exact mul_dvd_mul_left _ Iud
  have hle:=(Polynomial.le_rootMultiplicity_iff hp).mpr h2
  omega
 have hev:p.derivative.eval x≠0:=by
  rw[hq,derivative_mul,derivative_sub,derivative_X,derivative_C,sub_zero,one_mul,
   eval_add,eval_mul,eval_sub,eval_X,eval_C,sub_self,zero_mul,add_zero]
  exact hqn
 exact Polynomial.rootMultiplicity_eq_zero hev
theorem u08 (u:F) (hu:u≠0) (x:F):
  (C u).rootMultiplicity x=0:=
 Polynomial.rootMultiplicity_eq_zero (by simpa using hu)
private theorem P9 [CharP F 2] (p:F[X]) (x:F)
  (hp:p≠0) (D25:p.IsRoot x) (BIj:p.derivative.eval x≠0):
  p.rootMultiplicity x=1:=by
 have hge:1<=p.rootMultiplicity x:=(rootMultiplicity_pos hp).mpr D25
 have hle:p.rootMultiplicity x<=1:=by
  by_contra hgt
  have h2:(X-C x)^2∣p:=
   (pow_dvd_pow _ (by omega:2<=p.rootMultiplicity x)).trans (pow_rootMultiplicity_dvd p x)
  rcases h2 with ⟨q,hq⟩
  apply BIj
  rw[hq,derivative_mul,ur4,zero_mul,zero_add,
   eval_mul,eval_pow,eval_sub,eval_X,eval_C,sub_self,zero_pow (by decide),zero_mul]
 omega
end PolyHelpers
theorem FDL:LY≠0:=by
 obtain ⟨hMd,hμn,_⟩:=ucP.ue4
 intro z
 have hz:LY.derivative=0:=by rw[z,derivative_zero]
 exact hμn (C_eq_zero.mp (hMd.symm.trans hz))
theorem uup (i:I):
  (LY.map ι).rootMultiplicity (ι (BinaryIRSProfile.domain i))=1:=by
 have Po:LY.map ι≠0:=(Polynomial.map_ne_zero_iff ι.injective).mpr FDL
 have D25:(LY.map ι).IsRoot (ι (BinaryIRSProfile.domain i)):=by
  rw[IsRoot,eval_map_apply,ucP.ujw i,map_zero]
 have BIj:(LY.map ι).derivative.eval (ι (BinaryIRSProfile.domain i))≠0:=by
  obtain ⟨hMd,hμn,_⟩:=ucP.ue4
  rw[derivative_map,hMd,Polynomial.map_C,eval_C]
  exact fun z=>hμn (ι.injective (z.trans (map_zero ι).symm))
 exact P9 (LY.map ι) _ Po D25 BIj
theorem u5P (x:L)
  (away:∀ i:I,ι (BinaryIRSProfile.domain i)≠x):
  (LY.map ι).rootMultiplicity x=0:=
 Polynomial.rootMultiplicity_eq_zero (ucP.u0m x away)
theorem u8D {p:K[X]} {AFb:K} {n:ℕ}
  (AuL:(X-C (AFb^2))^n∣p):
  (X-C (ι AFb))^(2*n)∣(p.comp (X^2)).map ι:=by
 rcases AuL with ⟨q,hq⟩
 have hcomp:p.comp (X^2)=(X-C AFb)^(2*n)*q.comp (X^2):=by
  rw[hq,mul_comp,pow_comp,sub_comp,X_comp,C_comp]
  have hsq:X^2-C (AFb^2)=(X-C AFb)^2:=by
   rw[CharTwo.sub_eq_add,CharTwo.sub_eq_add,add_pow_char _ _ 2,map_pow]
  rw[hsq,<-pow_mul]
 rw[hcomp,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_sub,Polynomial.map_X,
  Polynomial.map_C]
 exact dvd_mul_right _ _
theorem M7H (D:Mt) (mid:D.gj 1=0)
  (i:I) (hk:D.k i=3):
  (D.gj 2).eval (BinaryIRSProfile.domain i)=0:=by
 set x:=BinaryIRSProfile.domain i
 set y:=D.y i
 have hbi:=(D.unm i).2 0 4 (by omega)
 change ((VZ x y D.f1).coeff 4).coeff 0=0 at hbi
 have BQq:VZ x y D.f1=
   C ((D.gj 2).comp (C x+X))*X^4+
   C ((D.gj 2*(C y)^4+D.gj 0).comp (C x+X)):=by
  have t:(C (C y)+X:Nd K)^4=(C (C y))^4+X^4:=K4 _ _
  rw[ICs D mid,uwC,ukZ,B05,uoE,
   C6E,t,B05,mul_add]
  simp only[<-map_pow,<-map_mul,add_comp,mul_comp,C_comp]
  rw[map_add]
  ring
 rw[BQq,coeff_add,coeff_C_mul_X_pow,ite_eq_left rfl,coeff_C,
  ite_eq_right (by decide:(4:ℕ)≠0),add_zero] at hbi
 simpa [Polynomial.coeff_zero_eq_eval_zero,eval_comp] using hbi
theorem Jsr (D:Mt) (mid:D.gj 1=0)
  (i:I) (BBB:D.f1.map (evalRingHom (BinaryIRSProfile.domain i))=0):
  (D.gj 2).eval (BinaryIRSProfile.domain i)=0:=by
 have hc:=congrArg (fun p:K[X]=>p.coeff 4) BBB
 rw[ICs D mid] at hc
 simpa [coeff_add,coeff_C_mul_X_pow,coeff_C] using hc
private theorem P6 {F:Type*} [Field F]
  (Res a XP L₀ B W:F[X]) (x:F) (ℓ b:ℕ)
  (M8:Res≠0) (D7H:Res=a*(a*L₀+XP*B)^4+XP*W^4)
  (hL:(X-C x)^ℓ∣L₀) (hB:(X-C x)^b∣B):
  min (5*a.rootMultiplicity x+4*ℓ)
   (min (a.rootMultiplicity x+4*XP.rootMultiplicity x+4*b)
      (XP.rootMultiplicity x+4*W.rootMultiplicity x))<=
   Res.rootMultiplicity x:=by
 set AmG:=a.rootMultiplicity x
 set C₀m:=XP.rootMultiplicity x
 set m:=W.rootMultiplicity x
 have LR:(X-C x)^AmG∣a:=pow_rootMultiplicity_dvd a x
 have LP:(X-C x)^C₀m∣XP:=pow_rootMultiplicity_dvd XP x
 have Q0:(X-C x)^m∣W:=pow_rootMultiplicity_dvd W x
 have hAL:(X-C x)^(AmG+ℓ)∣a*L₀:=by rw[pow_add];exact mul_dvd_mul LR hL
 have PR:(X-C x)^(C₀m+b)∣XP*B:=by rw[pow_add];exact mul_dvd_mul LP hB
 set t:=min (AmG+ℓ) (C₀m+b)
 have Mx:(X-C x)^t∣a*L₀+XP*B:=
  dvd_add ((pow_dvd_pow _ (min_le_left _ _)).trans hAL)
   ((pow_dvd_pow _ (min_le_right _ _)).trans PR)
 have M9:(X-C x)^(AmG+4*t)∣a*(a*L₀+XP*B)^4:=by
  rw[pow_add,mul_comm 4 t,pow_mul]
  exact mul_dvd_mul LR (pow_dvd_pow_of_dvd Mx 4)
 have MM:(X-C x)^(C₀m+4*m)∣XP*W^4:=by
  rw[pow_add,mul_comm 4 m,pow_mul]
  exact mul_dvd_mul LP (pow_dvd_pow_of_dvd Q0 4)
 set bound:=min (5*AmG+4*ℓ) (min (AmG+4*C₀m+4*b) (C₀m+4*m))
 have hb1:bound<=AmG+4*t:=by dsimp[bound,t];omega
 have hb2:bound<=C₀m+4*m:=by dsimp[bound];omega
 have Ls:(X-C x)^bound∣Res:=by
  rw[D7H]
  exact dvd_add ((pow_dvd_pow _ hb1).trans M9) ((pow_dvd_pow _ hb2).trans MM)
 exact (Polynomial.le_rootMultiplicity_iff M8).mpr Ls
theorem GAK {D:Mt} (S:Ra D)
  (mid:D.gj 1=0) (y:K) (x:L) (ℓ b:ℕ)
  (hL:(X-C x)^ℓ∣((D.AlS y 0).comp (X^2)).map ι)
  (hB:(X-C x)^b∣((D.AlS y 2).comp (X^2)).map ι):
  min (5*((D.gj 2).map ι).rootMultiplicity x+4*ℓ)
   (min (((D.gj 2).map ι).rootMultiplicity x+
      4*((D.gj 0+D.gj 2*C (y^4)).map ι).rootMultiplicity x+4*b)
      (((D.gj 0+D.gj 2*C (y^4)).map ι).rootMultiplicity x+
      4*((D.gj 2*D.gj 0).derivative.map ι).rootMultiplicity x))<=
   (D.APd.map ι).rootMultiplicity x:=by
 have D7H:=(uoi S mid y).2.2.2.2.2
 have Md:D.APd.map ι=
   ((D.gj 2).map ι)*
    (((D.gj 2).map ι)*(((D.AlS y 0).comp (X^2)).map ι)+
     ((D.gj 0+D.gj 2*C (y^4)).map ι)*(((D.AlS y 2).comp (X^2)).map ι))^4+
   ((D.gj 0+D.gj 2*C (y^4)).map ι)*((D.gj 2*D.gj 0).derivative.map ι)^4:=by
  have e:=congrArg (Polynomial.map ι) D7H
  simpa only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow] using e
 exact P6 (D.APd.map ι) ((D.gj 2).map ι)
  ((D.gj 0+D.gj 2*C (y^4)).map ι) (((D.AlS y 0).comp (X^2)).map ι)
  (((D.AlS y 2).comp (X^2)).map ι) ((D.gj 2*D.gj 0).derivative.map ι) x ℓ b
  ((Polynomial.map_ne_zero_iff ι.injective).mpr D.CLi) Md hL hB
theorem MtT (AmG XP m:ℕ) (Brw:AmG+XP-1<=m)
  (Axs:m % 4=(2*AmG) % 4) (h1:AmG+XP=1→m=0):
  AmG<=min (5*AmG) (min (AmG+4*XP) (XP+4*m)):=by
 by_cases hA:AmG=0
 .subst hA;omega
 .by_cases hA1:AmG=1
  .subst hA1
   by_cases hC0:XP=0
   .subst hC0
    have:=h1 rfl
    omega
   .omega
  .omega
theorem MtO (AmG XP m:ℕ) (Brw:AmG+XP-1<=m):
  AmG<=min (5*AmG) (min (AmG+4*XP) (XP+4*m))+1:=by
 omega
theorem MtP (AmG XP m:ℕ) (hC:1<=XP) (Brw:AmG+XP-1<=m)
  (Axs:m % 4=(2*AmG+2) % 4) (h1:AmG+XP=1→m=0):
  AmG+4<=min (5*AmG+8) (min (AmG+4*XP) (XP+4*m)):=by
 by_cases hA:AmG=0
 .subst hA
  by_cases hC1:XP=1
  .subst hC1
   have:=h1 rfl
   omega
  .omega
 .omega
theorem MtQ (AmG XP m:ℕ) (hC:3<=XP) (Brw:AmG+XP-1<=m)
  (Axs:m % 4=(2*AmG+2) % 4):
  AmG+11<=min (5*AmG+16) (min (AmG+4*XP) (XP+4*m)):=by
 omega
theorem MtR (AmG XP m:ℕ) (hA:1<=AmG) (hC:3<=XP)
  (Brw:AmG+XP-1<=m) (Axs:m % 4=(2*AmG+2) % 4):
  AmG+12<=min (5*AmG+16) (min (AmG+4*XP) (XP+4*m)):=by
 omega
theorem MtS (AmG XP m:ℕ) (hA:1<=AmG) (hC:5<=XP)
  (Brw:AmG+XP-1<=m) (Axs:m % 4=(2*AmG+2) % 4):
  AmG+27<=min (5*AmG+24) (min (AmG+4*XP+8) (XP+4*m)):=by
 omega
theorem IEM {D:Mt} (S:Ra D)
  (mid:D.gj 1=0) (Kw:∀ i,D.k i<=3)
  (R T:E)
  (normal:(D.f1.map KT).eval (iV S)/KT (D.gj 2)=
   (KT LY)^3*R^4+(KT LY)^4*T^4)
  (B:Finset L) (common:∀ x∈B,(∀ i:I,ι (BinaryIRSProfile.domain i)≠x)/\
   ((D.gj 2).map ι).eval x=0/\((D.gj 0).map ι).eval x=0):
  2097176+16*D.n3+sK D+4*B.card<=
   8*(D.Mg-5242874)+12*D.n0+7*D.n1:=by
 obtain ⟨μ,d,r,hμn,hdn,hrn,hWform⟩:=SfM S mid R T normal
 have hWn:(D.gj 2*D.gj 0).derivative≠0:=(uoi S mid 0).2.2.1
 have A2P:∀ p:K[X],p≠0→p.map ι≠0:=
  fun p hp=>(Polynomial.map_ne_zero_iff ι.injective).mpr hp
 have HZ7:∀ x:L,
   ((D.gj 2*D.gj 0).derivative.map ι).rootMultiplicity x % 4=
    (2*((D.gj 2).map ι).rootMultiplicity x+2*(LY.map ι).rootMultiplicity x) % 4:=by
  intro x
  have hM:=congrArg (Polynomial.map ι) hWform
  simp only[Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C] at hM
  have hrm:=congrArg (fun p:L[X]=>p.rootMultiplicity x) hM
  have A6n:(D.gj 2*D.gj 0).derivative.map ι≠0:=A2P _ hWn
  have I8G:(d.map ι)^4≠0:=pow_ne_zero 4 (A2P d hdn)
  have GqB:ι μ≠0:=fun z=>hμn (ι.injective (z.trans (map_zero ι).symm))
  have FRk:C (ι μ)≠0:=C_ne_zero.mpr GqB
  have EeC:((D.gj 2).map ι)^2≠0:=pow_ne_zero 2 (A2P _ D.ucc)
  have Gpr:(LY.map ι)^2≠0:=pow_ne_zero 2 (A2P LY FDL)
  have I8X:(r.map ι)^4≠0:=pow_ne_zero 4 (A2P r hrn)
  rw[rootMultiplicity_mul (mul_ne_zero A6n I8G),
   rootMultiplicity_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero FRk EeC) Gpr) I8X),
   rootMultiplicity_mul (mul_ne_zero (mul_ne_zero FRk EeC) Gpr),
   rootMultiplicity_mul (mul_ne_zero FRk EeC),
   uiK _ (A2P d hdn),
   uiK _ (A2P _ D.ucc),
   uiK _ (A2P LY FDL),
   uiK _ (A2P r hrn),
   u08 _ GqB,zero_add] at hrm
  omega
 have GR2:∀ (y:K) (x:L),
   ((D.gj 2).map ι).rootMultiplicity x+
    ((D.gj 0+D.gj 2*C (y^4)).map ι).rootMultiplicity x-1<=
    ((D.gj 2*D.gj 0).derivative.map ι).rootMultiplicity x/\
   (((D.gj 2).map ι).rootMultiplicity x+
    ((D.gj 0+D.gj 2*C (y^4)).map ι).rootMultiplicity x=1 ->
    ((D.gj 2*D.gj 0).derivative.map ι).rootMultiplicity x=0):=by
  intro y x
  have hAC:=(uoi S mid y).2.1
  have hCn:=(uoi S mid y).2.2.2.1
  have I72:(D.gj 2*(D.gj 0+D.gj 2*C (y^4))).map ι≠0:=
   A2P _ (mul_ne_zero D.ucc hCn)
  have Gb8:((D.gj 2*(D.gj 0+D.gj 2*C (y^4))).map ι).rootMultiplicity x=
    ((D.gj 2).map ι).rootMultiplicity x+((D.gj 0+D.gj 2*C (y^4)).map ι).rootMultiplicity x:=by
   rw[Polynomial.map_mul,
    rootMultiplicity_mul (mul_ne_zero (A2P _ D.ucc) (A2P _ hCn))]
  have hPd:((D.gj 2*(D.gj 0+D.gj 2*C (y^4))).map ι).derivative=
    (D.gj 2*D.gj 0).derivative.map ι:=by
   rw[derivative_map,hAC]
  refine ⟨?_,?_⟩
  .rw[<-Gb8,<-hPd]
   exact M3h _ x (hPd.symm ▸ A2P _ hWn)
  .intro h1
   rw[<-hPd]
   exact JrT _ x I72 (Gb8.trans h1)
 let node:I ↪ L:=⟨fun i=>ι (BinaryIRSProfile.domain i),
  fun _ _ e=>BinaryIRSProfile.domain.injective (ι.injective e)⟩
 let CJg:Finset L:=(Finset.univ:Finset I).map node
 let ext:Finset L:=((D.gj 2).map ι).roots.toFinset \ CJg
 let U:Finset L:=CJg ∪ ext
 have DQQ:Disjoint CJg ext:=Finset.disjoint_sdiff
 have Lx:((D.gj 2).map ι).roots.toFinset ⊆ U:=by
  intro x hx
  by_cases h:x∈CJg
  .exact Finset.mem_union_left _ h
  .exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx,h⟩)
 have sub:B ⊆ ext:=by
  intro x hx
  obtain ⟨away,ax,_⟩:=common x hx
  refine Finset.mem_sdiff.mpr ⟨Multiset.mem_toFinset.mpr
   ((mem_roots (A2P _ D.ucc)).mpr ax),?_⟩
  intro hin
  obtain ⟨i,_,eq⟩:=Finset.mem_map.mp hin
  exact away i eq
 have Mr:∀ x∈ext,((D.gj 2).map ι).rootMultiplicity x+(if x∈B then 4 else 0)<=
   (D.APd.map ι).rootMultiplicity x:=by
  intro x hx
  have MN:∀ i:I,ι (BinaryIRSProfile.domain i)≠x:=by
   intro i hi
   exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,hi⟩)
  have Axs:=HZ7 x
  rw[u5P x MN,mul_zero,add_zero] at Axs
  obtain ⟨Brw,h1⟩:=GR2 0 x
  have AdN:=GAK S mid 0 x 0 0 (by simp) (by simp)
  by_cases hb:x∈B
  .rw[if_pos hb]
   obtain ⟨_,ax,cx⟩:=common x hb
   have Bvh:=(rootMultiplicity_pos (A2P _ D.ucc)).mpr ax
   have cp:0<((D.gj 0+D.gj 2*C ((0:K)^4)).map ι).rootMultiplicity x:=by
    apply (rootMultiplicity_pos (A2P _ (uoi S mid 0).2.2.2.1)).mpr
    simpa [Polynomial.IsRoot] using cx
   omega
  .rw[if_neg hb,add_zero]
   exact (MtT _ _ _ Brw Axs h1).trans (by simpa using AdN)
 let ZJ (i:I):Prop:=
  D.k i=2/\D.f1.map (evalRingHom (BinaryIRSProfile.domain i))=0
 let floor (i:I):ℕ:=
  if D.k i=0 then 0
  else if D.k i=1 then 4
  else if D.k i=2 then (if ZJ i then 12 else 11)
  else 27
 let CAJ (i:I):ℕ:=if D.k i=0 then 1 else 0
 have MZ:∀ i:I,
   ((D.gj 2).map ι).rootMultiplicity (node i)+floor i<=
    (D.APd.map ι).rootMultiplicity (node i)+CAJ i:=by
  intro i
  have Axs:=HZ7 (node i)
  change ((D.gj 2*D.gj 0).derivative.map ι).rootMultiplicity (node i) % 4=
    (2*((D.gj 2).map ι).rootMultiplicity (node i)+
     2*(LY.map ι).rootMultiplicity (ι (BinaryIRSProfile.domain i))) % 4 at Axs
  rw[uup i,mul_one] at Axs
  obtain ⟨Brw,h1⟩:=GR2 (D.y i) (node i)
  have BdI:node i=ι (BinaryIRSProfile.domain i):=rfl
  have hL:(X-C (node i))^(2*D.k i)∣((D.AlS (D.y i) 0).comp (X^2)).map ι:=by
   rw[BdI]
   simpa only [Fin.val_zero,Nat.sub_zero] using
    u8D (D.upQ i 0).1
  have hB:(X-C (node i))^(2*(D.k i-2))∣((D.AlS (D.y i) 2).comp (X^2)).map ι:=
   u8D (D.upQ i 2).1
  have AdN:=GAK S mid (D.y i) (node i) (2*D.k i) (2*(D.k i-2)) hL hB
  have DE2:(X-C (node i))^(2*D.k i-1)∣(D.gj 0+D.gj 2*C ((D.y i)^4)).map ι:=by
   have hrec:=u2U D mid i
   have heq:D.gj 2*C (D.y i)^4+D.gj 0=D.gj 0+D.gj 2*C ((D.y i)^4):=by
    rw[<-map_pow];ring
   rw[heq] at hrec
   have hm:=_root_.map_dvd (Polynomial.mapRingHom ι) hrec
   rw[BdI]
   simpa only [Polynomial.coe_mapRingHom,Polynomial.map_pow,
    Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C] using hm
  have Csx:(D.gj 0+D.gj 2*C ((D.y i)^4)).map ι≠0:=
   A2P _ (uoi S mid (D.y i)).2.2.2.1
  have Csw:2*D.k i-1<=((D.gj 0+D.gj 2*C ((D.y i)^4)).map ι).rootMultiplicity (node i):=
   (Polynomial.le_rootMultiplicity_iff Csx).mpr DE2
  have Abb:=Kw i
  have BVB:D.k i=0\/D.k i=1\/D.k i=2\/D.k i=3:=by omega
  rcases BVB with hk | hk | hk | hk
  .simp only[floor,CAJ,hk,↓reduceIte,add_zero]
   have ha:=MtO _ _ _ Brw
   rw[hk] at AdN
   omega
  .simp only[floor,CAJ,hk,show (1:ℕ)≠0 by decide,↓reduceIte,add_zero]
   rw[hk] at AdN Csw
   have ha:=MtP _ _ _ (by omega) Brw Axs h1
   omega
  .simp only[floor,CAJ,hk,show (2:ℕ)≠0 by decide,show (2:ℕ)≠1 by decide,
    ↓reduceIte,add_zero]
   rw[hk] at AdN Csw
   by_cases he:ZJ i
   .simp only[he,↓reduceIte]
    have hAz:((D.gj 2).map ι).IsRoot (node i):=by
     rw[IsRoot,BdI,eval_map_apply,Jsr D mid i he.2,map_zero]
    have FRb:1<=((D.gj 2).map ι).rootMultiplicity (node i):=
     (rootMultiplicity_pos (A2P _ D.ucc)).mpr hAz
    have ha:=MtR _ _ _ FRb (by omega) Brw Axs
    omega
   .simp only[he,↓reduceIte]
    have ha:=MtQ _ _ _ (by omega) Brw Axs
    omega
  .simp only[floor,CAJ,hk,show (3:ℕ)≠0 by decide,show (3:ℕ)≠1 by decide,
    show (3:ℕ)≠2 by decide,↓reduceIte,add_zero]
   rw[hk] at AdN Csw
   have hAz:((D.gj 2).map ι).IsRoot (node i):=by
    rw[IsRoot,BdI,eval_map_apply,M7H D mid i hk,map_zero]
   have FRb:1<=((D.gj 2).map ι).rootMultiplicity (node i):=
    (rootMultiplicity_pos (A2P _ D.ucc)).mpr hAz
   have ha:=MtS _ _ _ FRb (by omega) Brw Axs
   omega
 have Q1:
   (∑ x∈CJg,((D.gj 2).map ι).rootMultiplicity x)+(∑ i:I,floor i)<=
    (∑ x∈CJg,(D.APd.map ι).rootMultiplicity x)+(∑ i:I,CAJ i):=by
  simp only[CJg,Finset.sum_map,<-Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun i _=>MZ i)
 have Ln:=Finset.sum_le_sum Mr
 rw[Finset.sum_add_distrib,<-Finset.sum_filter,
   show ext.filter (fun x=>x∈B)=B from
    Finset.ext (fun x=>by simp only[Finset.mem_filter];exact ⟨And.right,fun h=>⟨sub h,h⟩⟩),
   Finset.sum_const,smul_eq_mul] at Ln
 have Mo:
   (∑ x∈U,((D.gj 2).map ι).rootMultiplicity x)+(∑ i:I,floor i)+4*B.card<=
    (∑ x∈U,(D.APd.map ι).rootMultiplicity x)+(∑ i:I,CAJ i):=by
  rw[Finset.sum_union DQQ,Finset.sum_union DQQ]
  omega
 have It7:(∑ x∈U,((D.gj 2).map ι).rootMultiplicity x)=(D.gj 2).natDegree:=by
  rw[ujo _ _ Lx,natDegree_map_eq_of_injective ι.injective]
 have Etu:(∑ x∈U,(D.APd.map ι).rootMultiplicity x)<=D.APd.natDegree:=by
  have h:=uj9 (D.APd.map ι) U
  rwa [natDegree_map_eq_of_injective ι.injective] at h
 have Lq:=D.G3F
 have MP:(∑ i:I,CAJ i)=D.n0:=by
  unfold CAJ Mt.n0
  rw[Finset.sum_ite,Finset.sum_const_zero,add_zero,Finset.sum_const,smul_eq_mul,mul_one]
 have M5:(∑ i:I,floor i)=
   4*D.n1+11*D.n2+sK D+27*D.n3:=by
  have hpt:∀ i∈(Finset.univ:Finset I),floor i=
    (if D.k i=1 then 4 else 0)+(if D.k i=2 then 11 else 0)+
    (if ZJ i then 1 else 0)+(if 3<=D.k i then 27 else 0):=by
   intro i _
   have Abb:=Kw i
   dsimp only[floor,ZJ]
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
  rw[Finset.sum_congr rfl hpt]
  simp only[Finset.sum_add_distrib,Finset.sum_ite,Finset.sum_const_zero,add_zero,
   Finset.sum_const,smul_eq_mul,mul_one]
  unfold Mt.n1 Mt.n2 Mt.n3 sK
  dsimp only[ZJ]
  ring
 have Mc:=D.BMA
 have N0:=D.ARc
 change D.n0+D.n1+D.n2+D.n3=2097152 at Mc
 change 5*1048575<=D.Mg+1 at N0
 change D.APd.natDegree<=8*D.Mg-20*1048575+4+(D.gj 2).natDegree at Lq
 rw[It7,MP,M5] at Mo
 omega
theorem SfL {D:Mt} (S:Ra D)
  (mid:D.gj 1=0) (Kw:∀ i,D.k i<=3)
  (R T:E)
  (normal:(D.f1.map KT).eval (iV S)/KT (D.gj 2)=
   (KT LY)^3*R^4+(KT LY)^4*T^4):
  2097176+16*D.n3+sK D<=
   8*(D.Mg-5242874)+12*D.n0+7*D.n1:=by
 simpa using IEM S mid Kw R T normal ∅ (by simp)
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
private theorem N5 {J:Type*} [Fintype J] [DecidableEq J]
  (base extra Ov A W:ℕ) (pos:0<base) (ap:0<A)
  (R T Az:Finset J) (m b:J->ℕ)
  (hm:∀ i,m i=base+(if i∈R then extra else 0)+(if i∈T then Ov else 0))
  (hb:∀ i,b i=if i∈R then extra else 0)
  (K6:W<=2*(base*A+extra*R.card+Ov*T.card)-1)
  (many:A<=Az.card) (ACC:T⊆Az):
  W<∑ i,if i∈Az then 2*m i else 2*b i:=by
 have h (i:J):(if i∈Az then 2*m i else 2*b i)=
   ((if i∈Az then 2*base else 0)+(if i∈R then 2*extra else 0)+
    (if i∈T then 2*Ov else 0)):=by
  by_cases SP:i∈Az
  .simp only[ite_eq_left SP,hm]
   split_ifs<;>ring
  .have D1o:i∉T:=fun h=>SP (ACC h)
   simp only[ite_eq_right SP,ite_eq_right D1o,hb,add_zero,zero_add]
   split_ifs<;>rfl
 simp only[h,Finset.sum_add_distrib,<-Finset.sum_filter,Finset.filter_mem_eq_inter,
  Finset.univ_inter,Finset.sum_const,nsmul_eq_mul,Nat.cast_id]
 calc
  W<=2*(base*A+extra*R.card+Ov*T.card)-1:=K6
  _<2*(base*A+extra*R.card+Ov*T.card):=by
   apply Nat.sub_lt _ (by decide)
   positivity
  _<=2*(base*Az.card+extra*R.card+Ov*T.card):=
   Nat.mul_le_mul_left 2
    (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left base many) _) _)
  _=_:=by ring
theorem uxF {w W WF s q T H J:ℕ} (hw:1<w) (hs:1<=s) (hH:H<=T)
  (x:I↪K) (y:I->K[X]) (hy:∀ i,(y i).natDegree<=q)
  (k m b:I->ℕ) (reg:R->I) (br:R->ℕ)
  (marks:∀ i,b i≠0 ->∃ r,reg r=i/\br r=b i)
  (AIv tP:Finset I) (base extra Ov A:ℕ) (pos:0<base) (ap:0<A)
  (cover:∀ i∈AIv,∃ r,reg r=i/\br r=extra)
  (hm:∀ i,m i=base+(if i∈AIv then extra else 0)+(if i∈tP then Ov else 0))
  (hb:∀ i,b i=if i∈AIv then extra else 0)
  (K6:W<=2*(base*A+extra*AIv.card+Ov*tP.card)-1)
  (fc:UK w WF 1->K[X]) (F:Wa (Polynomial K))
  (heq:F=∑ e,cC (fc e)*ucS e.1) (height:UT q F<=H)
  (ADE:Irreducible F) (slope:F.natDegree=1) (inv:ADM F=0)
  (A5d:AAE w F<=WF) (hwf:w-1<=WF)
  (Ai0:Irreducible (AZy F)) (total:totalDegree F=5)
  (Uu:(F.coeff 1).natDegree=4) (AY6:∀ j,(F.coeff j).natDegree<=5)
  (ord:∀ i,AHM (localized (x i) (y i) fc) (k i))
  (ATb:∀ i,∃ a b,a+b=k i/\AVm (localized (x i) (y i) fc) a b≠0)
  (AsU:∀ r,k (reg r)=2) (AsA:∀ r,yN (F.coeff 1) (x (reg r))≠0)
  (AN3:(∑ i,Fintype.card (sS (m i) s q T))+
    (∑ r,Fintype.card (ubo.ATL (m (reg r)) s (br r) J (T+s*H)))+
    Fintype.card (AMF w (W-AAE w F) (s-1) q (T-UT q F) (J-5))<
   Fintype.card (AMF w W s q T J)+
    (∑ i,Fintype.card (sS (m i-k i) (s-1) q (T-H)))):
  ∃ (Q:Nd (Polynomial K)) (E:Finset K),Q≠0/\Q.natDegree<=J+4*s/\
   E.card<=Fintype.card R*H/\(∀ j a,((Q.coeff j).coeff a).natDegree<=T+s*H)/\
   ucT.Weighted.Vi Q w+2*extra*AIv.card<=W+s*(WF-(w-1))/\
   (∀ i,ALw (m i) (k i) s<=YJ Q (x i) (y i)+(if i∈AIv then 2*extra else 0))/\
   ∀ z∉E,∀ (P:K[X]) (Az:Finset I),P.natDegree<=w->ABm (ZG F z) P=0 ->
    (∀ i,i∈Az↔P.eval (x i)=(y i).eval z) ->
    A<=Az.card->tP⊆Az ->
    triEval Q z P=0:=by
 let JB:=W/(w-1)
 have BmV:Fintype.card (Aua Empty s JB T H Empty.elim)=0:=by
  simp only[Aua,Fintype.card_sigma,Fintype.sum_empty]
 have BmU:Fintype.card (AyE Empty s JB T H Empty.elim Empty.elim)=0:=by
  simp only[AyE,Fintype.card_sigma,Fintype.sum_empty]
 have hae:
   (∑ i,Fintype.card (sS (m i) s q T))+
    (∑ r,Fintype.card (ubo.ATL (m (reg r)) s (br r) J (T+s*H)))+
    Fintype.card (Aua Empty s JB T H Empty.elim)+
    Fintype.card (AMF w (W-AAE w F) (s-1) q (T-UT q F) (J-5))<
   Fintype.card (AMF w W s q T J)+
    (∑ i,Fintype.card (sS (m i-k i) (s-1) q (T-H)))+
    Fintype.card (AyE Empty s JB T H Empty.elim Empty.elim):=by
  rw[BmV,BmU,add_zero,add_zero]
  exact AN3
 obtain ⟨u,v,n,td,pr,re,_⟩:=interpolate hw hs hH (le_refl JB) x y hy k m reg
  (Empty.elim:Empty->I) br Empty.elim fc F heq height ADE slope inv Ai0 total AY6 ord ATb
  Empty.elim Empty.elim Empty.elim (fun x=>x.elim) (fun x=>x.elim)
  (fun x=>x.elim) (fun x=>x.elim) hae
 have deg:=uq4 F (source q T u) s J (AY6 0) Uu.le td
 obtain ⟨Q',E,qn,qd,ec,zd,wt,A0b,Kw⟩:=urR hw hs x y reg (Empty.elim:Empty->I)
  AIv extra k m b br Empty.elim Empty.elim cover (fun i hi=>Or.inl (marks i hi))
  fc F heq height ADE slope inv A5d hwf Uu ord AsU AsA
  u v n deg pr re Empty.elim (fun x=>x.elim) (fun x=>x.elim)
 refine ⟨Q',E,qn,qd,ec,zd,wt,A0b,?_⟩
 intro z hz P Az pd root SP many ACC
 have load:=N5 base extra Ov A W pos ap AIv tP Az m b hm hb K6 many ACC
 exact Kw z hz P Az pd root SP load
end ProximityPrize.SubmissionBinaryLower.udj
section
namespace ProximityPrize.SubmissionBinaryLower.ueX
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY N)
open ubi ubw ucq ucZ
open udD (VJ)
open ucK uck ucz udC ueS
open udH uda udR
open ucF (MG)
open udj (regular three interpolate uxF)
open ucg (count)
open ubx (Tg udz)
open udo (AQc)
open ucV (yN YJ)
open ucT.Weighted (Vi)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
def ACO:ℕ:=1476660
end ProximityPrize.SubmissionBinaryLower.ueX
end
namespace ProximityPrize.SubmissionBinaryLower.uBQ3
open udR ucF
open udH (AOD)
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
open udD (VJ)
open ucK uck ucz udC ueS
open udH uda udR
open ucF (MG)
open udj (regular three interpolate uxF)
open ucg (count)
open ubx (Tg udz)
open udo (AQc)
open ucV (yN YJ)
open ucT.Weighted (Vi)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private theorem Nt:
  PU 1048575 1154 13016 1155=
   ![667590,513599240,0,538547066283380,466247122634836235,0,0,0]:=
 AGC (by decide+kernel)
private theorem O0:
  PU 1048575 1154 13016 13015=
   ![14359960,97517197470,0,102254087183229750,889363091404757118765,0,0,0]:=AGB Nt (by decide+kernel)
private theorem Nz:
  PU 1048575 1154 13016 13016=
   ![14361114,97532216780,0,102269836055547719,889568062977975485300,0,0,0]:=AG9 O0 (by decide+kernel)
private theorem O2:
  AiE 1048575 1154 13016=
   (14361114,97532216780,102269836055547719,889568062977975485300):=by
 rw[uj1,Nz];rfl
private theorem N9:
  PU 1048575 1153 13011 1154=
   ![666435,512266370,0,537149452789565,464634276662973725,0,0,0]:=
 AGC (by decide+kernel)
private theorem Nn:
  PU 1048575 1153 13011 13010=
   ![14342331,97358126858,0,102087289733257613,887569206772805808845,0,0,0]:=AGB N9 (by decide+kernel)
private theorem NL:
  PU 1048575 1153 13011 13011=
   ![14343484,97373127388,0,102103018913338235,887773843405654701065,0,0,0]:=AG9 Nn (by decide+kernel)
private theorem Nr:
  AiE 1048575 1153 13011=
   (14343484,97373127388,102103018913338235,887773843405654701065):=by
 rw[uj1,NL];rfl
private theorem LL:
  Qc 4622 1154=21844656292/\Sv 4622 1154=76073152362128:=
 ubt.O3 (by decide+kernel)
private theorem LI:
  Qc 4622 1153=21827957293/\Sv 4622 1153=76007065396952:=
 ubt.O3 (by decide+kernel)
private theorem LC:
  Qc 4621 1153=21817959620/\Sv 4621 1153=75957791221237:=
 ubt.O3 (by decide+kernel)
private theorem L9:
  Qc 4620 1153=21807964254/\Sv 4620 1153=75908538366816:=
 ubt.O3 (by decide+kernel)
private theorem L8:
  Qc 5918 1154=36752738044/\Sv 5918 1154=159602267691152:=
 ubt.O3 (by decide+kernel)
private theorem L7:
  Qc 5915 1153=36684917779/\Sv 5915 1153=159221557665731:=
 ubt.O3 (by decide+kernel)
attribute [local irreducible] Qc Sv
def IBc (Lc:ℕ):ℕ:=2*(4622*ACO+1296*Lc)-1
noncomputable def uqH {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q) (i:I):ℕ:=
 4622+if i∈three f then 1296 else 0
def utg (q T H m k:ℕ):ℤ:=
 (Qc m 1154:ℤ)*(T+1)-q*Sv m 1154 -
  ((Qc (m-k) 1153:ℤ)*((T:ℤ)-H+1)-q*Sv (m-k) 1153)
def G2e (q T H:ℕ) (n₀ LG Lc:ℤ):ℤ:=
 let c:=utg q T H 4622 2
 2097152*c+n₀*(utg q T H 4622 0-c)+
  LG*(utg q T H 4622 1-c)+Lc*(utg q T H 5918 3-c)
def uuY (q:ℕ) (W WF:ℤ) (H:ℕ) (n₀ LG Lc:ℤ):ℤ:=
 let T:=1405376903*q
 ((W+1)*(((T:ℤ)+1)*14361114-q*97532216780) -
  (((T:ℤ)+1)*102269836055547719-q*889568062977975485300)) -
 ((W-WF+2)*(((T:ℤ)-H+1)*14343484-q*97373127388) -
  (((T:ℤ)-H+1)*102103018913338235-q*887773843405654701065)) -
 2*G2e q T H n₀ LG Lc
def u4Z (q:ℕ) (upper:Bool) (t n₀ LG Lc:ℤ):ℤ:=
 if q=1 then
  if upper=false then
   -6830074726009209477137+20157903763366148*t+56195313448682240*n₀+28094414541144886*LG -23272310577170422*Lc
  else
   -6829984651984053017303+20157903160939820*t+56195311769266964*n₀+28094413701534142*LG -23271998752224346*Lc
 else
  if upper=false then
   -13660149447158600037970+40315807512388812*t+112390626857378402*n₀+56188829062299040*LG -46544621137781350*Lc
  else
   -13659969299108287118302+40315806307536156*t+112390623498547850*n₀+56188827383077552*LG -46543997487889198*Lc
theorem Myz (q:ℕ) (hq:q=1\/q=2) (upper:Bool)
  (t n₀ LG Lc:ℤ):
  uuY q (9244*ACO-1+2592*Lc) (t+5242874)
   ((if upper then 42 else 0)*q) n₀ LG Lc=
  u4Z q upper t n₀ LG Lc:=by
 rcases hq with rfl | rfl<;>cases upper<;>
  norm_num[uuY,u4Z,G2e,utg,ACO,
   LL.1,LL.2,LI.1,LI.2,
   LC.1,LC.2,L9.1,L9.2,
   L8.1,L8.2,L7.1,L7.2]<;>
  ring
private theorem N6 (q:ℕ) (W WF:ℤ) (H:ℕ) (n₀ LG Lc:ℤ)
  (hp:0<q) (hi:H<=42*q)
  (p0:0<uuY q W WF 0 n₀ LG Lc)
  (p1:0<uuY q W WF (42*q) n₀ LG Lc):
  0<uuY q W WF H n₀ LG Lc:=by
 have eq:(42*(q:ℤ))*uuY q W WF H n₀ LG Lc=
   ((42*(q:ℤ))-H)*uuY q W WF 0 n₀ LG Lc+
   (H:ℤ)*uuY q W WF (42*q) n₀ LG Lc:=by
  unfold uuY G2e utg
  push_cast;ring
 by_contra! hle
 have hL:42*(q:ℤ)*uuY q W WF H n₀ LG Lc<=0:=
  mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
 have h1:0<=(H:ℤ):=Int.natCast_nonneg H
 have h2:0<=42*(q:ℤ)-H:=by omega
 rcases (show 0<(H:ℤ)\/0<42*(q:ℤ)-H by omega) with a | a
 .have:=mul_pos a p1;have:=mul_nonneg h2 p0.le;omega
 .have:=mul_pos a p0;have:=mul_nonneg h1 p1.le;omega
def JiQ (q:ℕ) (t n₀ LG Lc:ℤ):Prop:=
 0<u4Z q false t n₀ LG Lc/\
 0<u4Z q true t n₀ LG Lc
theorem SGR (q:ℕ) (hq:q=1\/q=2)
  (t n₀ LG Lc:ℕ) (hv:Lc<=96471) (vn:Lc<=t)
  (A01:¬JiQ q t n₀ LG Lc):
  t+5242874<=5693150/\n₀+LG<=243800+2*Lc:=by
 have ATm:1000*t+1392*(n₀+LG)<=338829000+1155*Lc:=by
  unfold JiQ at A01
  push Not at A01
  by_cases h0:0<u4Z q false t n₀ LG Lc
  .have h1:=A01 h0
   rcases hq with rfl | rfl<;>unfold u4Z at h1<;>omega
  .have h1:u4Z q false t n₀ LG Lc<=0:=le_of_not_gt h0
   rcases hq with rfl | rfl<;>unfold u4Z at h1<;>omega
 omega
def Msn (Kc Kl:I->K) (q:ℕ) (S:Finset K) (P:K->K[X]) (Az:K->Finset I):Prop:=
 ∃ Q:Nd (Polynomial K),Q≠0/\Q.natDegree<=17633/\
  (∀ j a,((Q.coeff j).coeff a).natDegree<=1405425371*q)/\
  Vi Q wY<=19468726579/\
  (∀ z∈S,BCHKSSubstitutionVanish.triEval Q z (P z)=0)/\
  (∀ z∈S,(Vi Q wY:ℤ) -
   (∑ i∈Az z,(YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i):ℤ))+
   2*(4622:ℤ)*((Az z).card-(ACO:ℤ))<=107205446)
private theorem P5 {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q)
  (T H:ℕ) (US:∀ i,f.k i<=3):
  (∑ i:I,utg q T H (uqH f i) (f.k i))=
   G2e q T H (count f.k 0) (count f.k 1) (count f.k 3):=by
 let c:=utg q T H 4622 2
 have term (i:I):
   utg q T H (uqH f i) (f.k i)=
   c+(if f.k i=0 then utg q T H 4622 0-c else 0)+
    (if f.k i=1 then utg q T H 4622 1-c else 0)+
    (if f.k i=3 then utg q T H 5918 3-c else 0):=by
  have hk:=US i
  interval_cases h:f.k i<;>simp[uqH,three,h,c]
 simp only[term,Finset.sum_add_distrib,<-Finset.sum_filter,
  Finset.sum_const,nsmul_eq_mul,Finset.card_univ,
  BinaryLargeGap.AsL,count,G2e,c]
 rfl
private theorem N8 (W q T:ℕ) (h:1048575*13015<=W) (r:q*13015<=T+1):
  (AUh 1048575 W 1154 q T 13015 1:ℤ)=
   ((W:ℤ)+1)*(((T:ℤ)+1)*14361114-q*97532216780) -
    (((T:ℤ)+1)*102269836055547719-q*889568062977975485300):=by
 have ss:=ulF 1048575 W 1154 q T 13015 1 (by decide) (by decide) h r
 dsimp only at ss
 rw[O2] at ss
 dsimp only at ss
 zify at ss
 linear_combination ss
private theorem On (W WF q T H:ℕ) (hW:WF<=W) (hT:H<=T)
  (h:1048575*13010<=W-WF) (r:q*13010<=T-H+1):
  (AUh 1048575 (W-WF) 1153 q (T-H) 13010 2:ℤ)=
   ((W:ℤ)-WF+2)*(((T:ℤ)-H+1)*14343484-q*97373127388) -
    (((T:ℤ)-H+1)*102103018913338235-q*887773843405654701065):=by
 have cs:=ulF 1048575 (W-WF) 1153 q (T-H) 13010 2 (by decide) (by decide) h r
 dsimp only at cs
 rw[Nr] at cs
 dsimp only at cs
 zify [hW,hT] at cs
 linear_combination cs
private theorem N7 (wf Lc:ℕ) (hwf:wf<=5872020):
  1048575*13015<=2*(4622*1476660+1296*Lc)-1/\
  1048575*13010<=2*(4622*1476660+1296*Lc)-1-wf/\
  wf<=2*(4622*1476660+1296*Lc)-1:=by
 omega
theorem SGQ {Kc Kl:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model Kc Kl q) (ACs:5242874<=f.WF) (ALl:f.WF<=5872020)
  (height:UT q f.F<=42*q) (US:∀ i,f.k i<=3)
  (A9d:(three f).card<=96471) (vn:count f.k 3<=f.WF-5242874)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (deg:∀ z∈S,(P z).natDegree<=wY)
  (van:∀ z∈S,ABm (ZG f.F z) (P z)=0)
  (many:∀ z∈S,ACO<=(Az z).card)
  (agree:∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=Kc i+z^q*Kl i)
  (ACC:∀ z∈S,three f ⊆ Az z)
  (O1:∀ z∈S,VJ f.WF f.k (Az z)<=92899):
  Msn Kc Kl q S P Az \/
   (f.WF<=5693150/\count f.k 0+count f.k 1<=243800+2*count f.k 3):=by
 have BGV:(three f).card=count f.k 3:=rfl
 by_cases A4y:JiQ q (f.WF-5242874:ℕ) (count f.k 0) (count f.k 1) (count f.k 3)
 .left
  let H:=UT q f.F
  let T:=1405376903*q
  let W:=IBc (three f).card
  have BHB:(W:ℤ)=9244*ACO-1+2592*((count f.k 3:ℕ):ℤ):=by
   dsimp only[W,IBc,ACO]
   rw[BGV]
   omega
  have Bo8:((f.WF-5242874:ℕ):ℤ)+5242874=(f.WF:ℤ):=by omega
  have hp0:0<uuY q W f.WF 0 (count f.k 0) (count f.k 1) (count f.k 3):=by
   have he:=Myz q hq false (f.WF-5242874:ℕ) (count f.k 0) (count f.k 1) (count f.k 3)
   rw[ite_eq_right Bool.false_ne_true,zero_mul,<-BHB,Bo8] at he
   exact he.symm ▸ A4y.1
  have hp1:0<uuY q W f.WF (42*q) (count f.k 0) (count f.k 1) (count f.k 3):=by
   have he:=Myz q hq true (f.WF-5242874:ℕ) (count f.k 0) (count f.k 1) (count f.k 3)
   rw[ite_eq_left rfl,<-BHB,Bo8] at he
   exact he.symm ▸ A4y.2
  have AGG:0<uuY q W f.WF H (count f.k 0) (count f.k 1) (count f.k 3):=
   N6 q W f.WF H (count f.k 0) (count f.k 1) (count f.k 3)
    (by rcases hq with rfl | rfl<;>decide) height hp0 hp1
  have hT:H<=T:=height.trans (Nat.mul_le_mul_right q (by decide))
  obtain ⟨hsr,hcr,hWle⟩:=N7 f.WF (three f).card ALl
  have hrt:q*13015<=T+1:=by rcases hq with rfl | rfl<;>decide
  have hrc:q*13010<=T-H+1:=by rcases hq with rfl | rfl<;>omega
  have AxE (i:I):
    utg q T H (uqH f i) (f.k i)=
     (Fintype.card (sS (uqH f i) 1154 q T):ℤ) -
      Fintype.card (sS (uqH f i-f.k i) 1153 q (T-H)):=by
   have hd:uqH f i<=5918:=by unfold uqH;split_ifs<;>omega
   have hr1:q*(1154+2*uqH f i)<=T+1:=by rcases hq with rfl | rfl<;>omega
   have hr2:q*(1153+2*(uqH f i-f.k i))<=T-H+1:=by
    have:=Nat.sub_le (uqH f i) (f.k i)
    rcases hq with rfl | rfl<;>omega
   have a:=udb (uqH f i) 1154 q T hr1
   have b:=udb (uqH f i-f.k i) 1153 q (T-H) hr2
   unfold utg
   zify [hT] at a b
   linarith only[a,b]
  have BPj:=(uki wY W 1154 q T 13015 (by decide) hsr).1
  have BY0:=(uki wY (W-f.WF) 1153 q (T-H) 13010 (by decide) hcr).2
  have hse:=N8 W q T hsr hrt
  have hce:=On W f.WF q T H hWle hT hcr hrc
  have A5i:
    (∑ i,Fintype.card (sS (uqH f i) 1154 q T))+
     Fintype.card (AMF wY (W-AAE wY f.F) 1153 q (T-H) 13010)<
    Fintype.card (AMF wY W 1154 q T 13015)+
     ∑ i,Fintype.card (sS (uqH f i-f.k i) 1153 q (T-H)):=by
   rw[f.fw]
   have ASi:(AUh wY (W-f.WF) 1153 q (T-H) 13010 2:ℤ)+
     2*(∑ i,utg q T H (uqH f i) (f.k i))<
     (AUh wY W 1154 q T 13015 1:ℤ):=by
    rw[P5 f T H US]
    change (AUh 1048575 (W-f.WF) 1153 q (T-H) 13010 2:ℤ)+_<
     (AUh 1048575 W 1154 q T 13015 1:ℤ)
    rw[hse,hce]
    unfold uuY at AGG
    dsimp only[T,H,W] at AGG ⊢
    linarith only[AGG]
   simp only[AxE,Finset.sum_sub_distrib,<-Nat.cast_sum] at ASi
   omega
  obtain ⟨Q,E,qn,qd,ZJ,BCL,wt,ord,roots⟩:=uxF
   (R:=Fin 0) (w:=wY) (W:=W) (WF:=f.WF) (s:=1154) (q:=q) (T:=T) (H:=H) (J:=13015)
   (by decide) (by decide) hT BinaryIRSProfile.domain (Tg Kc Kl q)
   (ubx.ugF Kc Kl q) f.k (uqH f) (fun _=>0)
   Fin.elim0 (fun _=>0) (fun _ h=>(h rfl).elim) ∅ (three f) 4622 0 1296 ACO
   (by decide) (by decide) (fun _ h=>(Finset.notMem_empty _ h).elim)
   (fun i=>by simp[uqH]) (fun i=>by simp) (by simp[W,IBc])
   f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.fw.le f.lower f.BCh
   (urD f.F f.slope (f.degree 0) f.Uu) f.Uu f.degree f.ord f.ATb
   (fun r=>r.elim0) (fun r=>r.elim0)
   (by simpa only [Finset.univ_eq_empty,Finset.sum_empty,add_zero] using A5i)
  simp only[Fintype.card_fin,zero_mul] at ZJ
  have DeR:E=∅:=Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero ZJ)
  have hwt:Vi Q wY<=W+1154*(f.WF-(wY-1)):=by simpa using wt
  have Bhi:Vi Q wY<=19468726579:=by
   have:W+1154*(f.WF-(wY-1))<=19468726579:=by
    dsimp only[W,IBc,ACO]
    change 2*(4622*1476660+1296*(three f).card)-1+1154*(f.WF-1048574)<=_
    omega
   exact hwt.trans this
  have Bhh:∀ j a,((Q.coeff j).coeff a).natDegree<=1405425371*q:=by
   intro j a
   have:=BCL j a
   have:T+1154*H<=1405425371*q:=by dsimp only[T,H];omega
   exact (BCL j a).trans this
  have Bhg:∀ z∈S,BCHKSSubstitutionVanish.triEval Q z (P z)=0:=fun z hz=>
   roots z (by simp[DeR]) (P z) (Az z) (deg z hz) (van z hz)
    (fun i=>by rw[udz];exact agree z hz i) (many z hz) (ACC z hz)
  have BiU:∀ z∈S,(Vi Q wY:ℤ) -
    (∑ i∈Az z,(YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i):ℤ))+
    2*(4622:ℤ)*((Az z).card-(ACO:ℤ))<=107205446:=by
   intro z hz
   have hsite (i:I):
     (9244:ℤ)+(if i∈three f then (2592:ℤ) else 0)+
      (1154:ℤ)*ucU.charge (f.k i)<=
      YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i):=by
    have o:ALw (uqH f i) (f.k i) 1154<=
      YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i):=by
     simpa using ord i
    have hk:=US i
    unfold ALw uqH at o
    unfold ucU.charge
    rw[min_eq_left hk]
    by_cases hi:i∈three f<;>simp only[hi,ite_true,ite_false,add_zero] at o ⊢<;>
     interval_cases h:f.k i<;>simp at o ⊢<;>omega
   have A02:=Finset.sum_le_sum (fun i (_:i∈Az z)=>hsite i)
   rw[Finset.sum_add_distrib,Finset.sum_add_distrib,<-Finset.sum_filter,
    Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr (ACC z hz),
    Finset.sum_const,Finset.sum_const,<-Finset.mul_sum] at A02
   simp only[nsmul_eq_mul] at A02
   have hcg:=urQ f US (Az z)
   have hgg:=O1 z hz
   rw[<-hcg] at hgg
   have hfl:wY-1<=f.WF:=f.lower
   have BbD:(Vi Q wY:ℤ)<=
     (9244*ACO-1+2592*((three f).card:ℤ))+1154*((f.WF:ℤ)-1048574):=by
    have:=Int.ofNat_le.mpr hwt
    push_cast [Nat.cast_sub hfl] at this
    rw[BHB,<-BGV,show ((wY-1:ℕ):ℤ)=1048574 by decide] at this
    exact this
   push_cast at A02 ⊢
   linarith only[A02,BbD,hgg]
  exact ⟨Q,qn,qd.trans (by decide),Bhh,Bhi,Bhg,BiU⟩
 .right
  have result:=SGR q hq (f.WF-5242874) (count f.k 0) (count f.k 1) (count f.k 3) A9d vn A4y
  omega
end ProximityPrize.SubmissionBinaryLower.ueX
end
section
namespace ProximityPrize.SubmissionBinaryLower.ueX
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY N)
open ubi ubw ucq ucZ
open udD (VJ)
open ucK uck ucz udC ueS
open udH uda udR
open ucF (MG)
open udj (regular three interpolate uxF)
open ucg (count)
open ubx (Tg udz)
open udo (AQc)
open ucV (yN YJ)
open ucT.Weighted (Vi)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6500
private theorem uvr {R:Type} [Fintype R] (m s b J T:ℕ)
  (lo:2*m<=J+s) (hi:b<=m) (n:ℕ) (g:R->ℕ)
  (cnt:Fintype.card R=n) (eq:∀j,g j=m):
  (∑j,Fintype.card (ubo.ATL (g j) s b J T))=
  n*(AEF m s b J*(T+1)):=by
 simp only[eq,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,cnt,
  ubo.CRD m s b J T lo hi]
 rfl
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
attribute [local irreducible] Qc Sv
namespace uAZB
private theorem uow:
  PU 1048575 2483 29409 2484=
   ![3086370,5108971140,0,5357136858639930,9977667399216869625,0,0,0]:=
 AGC (by decide+kernel)
private theorem u2C:
  PU 1048575 2483 29409 29408=
   ![69952124,1071316858278,0,1123355989117247762,22072494114174767977683,0,0,0]:=AGB uow (by decide+kernel)
private theorem uox:
  PU 1048575 2483 29409 29409=
   ![69954607,1071389878342,0,1123432556127775159,22074745796820357668659,0,0,0]:=AG9 u2C (by decide+kernel)
private theorem uoy:
  AiE 1048575 2483 29409=
   (69954607,1071389878342,1123432556127775159,22074745796820357668659):=by
 rw[uj1,uox];rfl
private theorem uot:
  PU 1048575 2482 29404 2483=
   ![3083886,5102803368,0,5350669490198916,9961608923377831863,0,0,0]:=
 AGC (by decide+kernel)
private theorem u2B:
  PU 1048575 2482 29404 29403=
   ![69912786,1070522548348,0,1122523095664641376,22052356616707461917803,0,0,0]:=AGB uot (by decide+kernel)
private theorem uou:
  PU 1048575 2482 29404 29404=
   ![69915268,1070595526594,0,1122599618825861905,22054606627216829131990,0,0,0]:=AG9 u2B (by decide+kernel)
private theorem uov:
  AiE 1048575 2482 29404=
   (69915268,1070595526594,1122599618825861905,22054606627216829131990):=by
 rw[uj1,uou];rfl
private theorem uuX:
  Qc 10199 2483=229456856670/\Sv 10199 2483=1758103938543415:=
 ubt.O3 (by decide+kernel)
private theorem uuW:
  Qc 10199 2482=229375069584/\Sv 10199 2482=1757394100965417:=
 ubt.O3 (by decide+kernel)
private theorem u4Y:
  Qc 10197 2483=229361712543/\Sv 10197 2483=1757070804283107:=
 ubt.O3 (by decide+kernel)
private theorem uuT:
  Qc 10196 2482=229232414583/\Sv 10196 2482=1755845175466908:=
 ubt.O3 (by decide+kernel)
private theorem uuS:
  Qc 10428 2483=240482233878/\Sv 10428 2483=1879097473162145:=
 ubt.O3 (by decide+kernel)
private theorem uuR:
  Qc 10426 2482=240298909318/\Sv 10426 2482=1877259297451148:=
 ubt.O3 (by decide+kernel)
private theorem u4X:
  Qc 10195 2483=229266588284/\Sv 10195 2483=1756038075210791:=
 ubt.O3 (by decide+kernel)
private theorem uuQ:
  Qc 10193 2482=229089804267/\Sv 10193 2482=1754297161184919:=
 ubt.O3 (by decide+kernel)
private theorem uuV:
  Qc 13463 2483=411206738238/\Sv 13463 2483=4041782868957495:=
 ubt.O3 (by decide+kernel)
private theorem uuU:
  Qc 13460 2482=410864547351/\Sv 13460 2482=4037454325062300:=
 ubt.O3 (by decide+kernel)
noncomputable def ufJ {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q):ℕ:=
 20390*ACO+466*(regular f).card+2*235680+6540*(three f).card -
  2*(f.WF-5242874)-1
noncomputable def jQ {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q) (i:I):ℕ:=
 if f.k i=0 then 10199
 else if f.k i=1 then 10197
 else if f.k i=2 then (if i∈regular f then 10428 else 10195)
 else 13463
noncomputable def ufg {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q) (i:I):ℕ:=
 if i∈regular f then 233 else 0
def uc6 (q T H m k:ℕ):ℤ:=
 (Qc m 2483:ℤ)*(T+1)-q*Sv m 2483 -
  ((Qc (m-k) 2482:ℤ)*((T:ℤ)-H+1)-q*Sv (m-k) 2482)
def uhE (q T H:ℕ) (n₀ LG Lc ABk nX:ℕ):ℤ:=
 (n₀:ℤ)*uc6 q T H 10199 0+
 (LG:ℤ)*uc6 q T H 10197 1+
 (nX:ℤ)*uc6 q T H 10195 2+
 (ABk:ℤ)*uc6 q T H 10428 2+
 (Lc:ℤ)*uc6 q T H 13463 3
def ueB (q:ℕ) (W WF:ℤ) (H n₀ LG Lc ABk nX:ℕ):ℤ:=
 let T:=655299148*q
 ((W+1)*(((T:ℤ)+1)*69954607-q*1071389878342) -
  (((T:ℤ)+1)*1123432556127775159-q*22074745796820357668659)) -
 ((W-WF+2)*(((T:ℤ)-H+1)*69915268-q*1070595526594) -
  (((T:ℤ)-H+1)*1122599618825861905-q*22054606627216829131990)) -
 2*(uhE q T H n₀ LG Lc ABk nX+
  (ABk:ℤ)*(AEF 10428 2483 233 29408:ℤ)*((T:ℤ)+2483*H+1))
def ug6 (q:ℕ) (upper:Bool) (t n₀ LG Lc nX:ℤ):ℤ:=
 if q=1 then
  if upper=false then
   -15327293716735023706503+45762788989238812*t+124500929575472008*n₀+62234290557055958*LG -48188367980434276*Lc+175644544318*nX
  else
   -15326653240434341794809+45762780179915044*t+124501026390490336*n₀+62234399355094370*LG -48184311955734136*Lc+296421849274*nX
 else
  if upper=false then
   -30654587410084032195188+91525577908641034*t+249001858960950154*n₀+124468581019139802*LG -96376735887331872*Lc+351289088636*nX
  else
   -30653306457482668371800+91525560289993498*t+249002052590986810*n₀+124468798615216626*LG -96368623837931592*Lc+592843698548*nX
theorem unk (q:ℕ) (hq:q=1\/q=2) (upper:Bool)
  (t:ℤ) (n₀ LG Lc ABk nX:ℕ) (partition:n₀+LG+Lc+ABk+nX=2097152):
  ueB q (20390*ACO-1+466*(ABk:ℤ)+2*(235680-t)+6540*(Lc:ℤ))
   (t+5242874) ((if upper then 42 else 0)*q) n₀ LG Lc ABk nX=
  ug6 q upper t n₀ LG Lc nX:=by
 have part:(ABk:ℤ)=2097152-(n₀:ℤ)-LG-Lc-nX:=by omega
 rcases hq with rfl | rfl<;>cases upper<;>
  norm_num[ueB,ug6,uhE,uc6,AEF,ACO,
   uuX.1,uuX.2,uuW.1,uuW.2,
   u4Y.1,u4Y.2,uuT.1,uuT.2,
   uuS.1,uuS.2,uuR.1,uuR.2,
   u4X.1,u4X.2,uuQ.1,uuQ.2,
   uuV.1,uuV.2,uuU.1,uuU.2,part]<;>
  ring
private theorem usC (q:ℕ) (W WF:ℤ) (H n₀ LG Lc ABk nX:ℕ)
  (hp:0<q) (hi:H<=42*q)
  (p0:0<ueB q W WF 0 n₀ LG Lc ABk nX)
  (p1:0<ueB q W WF (42*q) n₀ LG Lc ABk nX):
  0<ueB q W WF H n₀ LG Lc ABk nX:=by
 have eq:(42*(q:ℤ))*ueB q W WF H n₀ LG Lc ABk nX=
   ((42*(q:ℤ))-H)*ueB q W WF 0 n₀ LG Lc ABk nX+
   (H:ℤ)*ueB q W WF (42*q) n₀ LG Lc ABk nX:=by
  unfold ueB uhE uc6
  push_cast;ring
 by_contra! hle
 have hL:42*(q:ℤ)*ueB q W WF H n₀ LG Lc ABk nX<=0:=
  mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
 have h1:0<=(H:ℤ):=Int.natCast_nonneg H
 have h2:0<=42*(q:ℤ)-H:=by omega
 rcases (show 0<(H:ℤ)\/0<42*(q:ℤ)-H by omega) with a | a
 .have:=mul_pos a p1;have:=mul_nonneg h2 p0.le;omega
 .have:=mul_pos a p0;have:=mul_nonneg h1 p1.le;omega
def ulO (q:ℕ) (t n₀ LG Lc nX:ℤ):Prop:=
 0<ug6 q false t n₀ LG Lc nX/\
 0<ug6 q true t n₀ LG Lc nX
theorem usD (q:ℕ) (hq:q=1\/q=2)
  (t n₀ LG Lc nX:ℕ) (h3:Lc<=t) (hv:Lc<=96471) (A01:¬ulO q t n₀ LG Lc nX):
  1000*t+1360*(n₀+LG)<=334947000+1053*Lc:=by
 have result:1000*t+1360*(n₀+LG)<=334947000+1053*Lc:=by
  unfold ulO at A01
  push Not at A01
  by_cases h0:0<ug6 q false t n₀ LG Lc nX
  .have h1:=A01 h0
   rcases hq with rfl | rfl<;>unfold ug6 at h1<;>omega
  .have h1:ug6 q false t n₀ LG Lc nX<=0:=le_of_not_gt h0
   rcases hq with rfl | rfl<;>unfold ug6 at h1<;>omega
 exact result
def uj2 (Kc Kl:I->K) (q:ℕ) (S:Finset K) (P:K->K[X]) (Az:K->Finset I):Prop:=
 ∃ (Q:Nd (Polynomial K)) (E:Finset K),Q≠0/\Q.natDegree<=39340/\
  E.card<=2097152*(42*q)/\
  (∀ j a,((Q.coeff j).coeff a).natDegree<=655403434*q)/\
  Vi Q wY<=42272070755/\
  (∀ z∈S,z ∉ E->BCHKSSubstitutionVanish.triEval Q z (P z)=0)/\
  (∀ z∈S,(Vi Q wY:ℤ) -
   (∑ i∈Az z,(YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i):ℤ))+
   2*(10198:ℤ)*((Az z).card-(ACO:ℤ))<=230482419)
private theorem un8 (W q T:ℕ) (h:1048575*29408<=W) (r:q*29408<=T+1):
  (AUh 1048575 W 2483 q T 29408 1:ℤ)=
   ((W:ℤ)+1)*(((T:ℤ)+1)*69954607-q*1071389878342) -
    (((T:ℤ)+1)*1123432556127775159-q*22074745796820357668659):=by
 have ss:=ulF 1048575 W 2483 q T 29408 1 (by decide) (by decide) h r
 dsimp only at ss
 rw[uoy] at ss
 dsimp only at ss
 zify at ss
 linear_combination ss
private theorem un5 (W WF q T H:ℕ) (hW:WF<=W) (hT:H<=T)
  (h:1048575*29403<=W-WF) (r:q*29403<=T-H+1):
  (AUh 1048575 (W-WF) 2482 q (T-H) 29403 2:ℤ)=
   ((W:ℤ)-WF+2)*(((T:ℤ)-H+1)*69915268-q*1070595526594) -
    (((T:ℤ)-H+1)*1122599618825861905-q*22054606627216829131990):=by
 have cs:=ulF 1048575 (W-WF) 2482 q (T-H) 29403 2 (by decide) (by decide) h r
 dsimp only at cs
 rw[uov] at cs
 dsimp only at cs
 zify [hW,hT] at cs
 linear_combination cs
private theorem usG
  {K':Type} [Field K'] [CharP K' 2]
  {I' R':Type*} [Fintype I'] [DecidableEq I'] [Fintype R']
  {w W WF s q T H J:ℕ} (hw:1<w) (hs:1<=s) (hH:H<=T)
  (x:I' ↪ K') (y:I'->K'[X]) (hy:∀ i,(y i).natDegree<=q)
  (k m b:I'->ℕ) (reg:R'->I') (br:R'->ℕ)
  (AIv:Finset I') (extra:ℕ)
  (cover:∀ i∈AIv,∃ r,reg r=i/\br r=extra)
  (marks:∀ i,b i≠0 ->∃ r,reg r=i/\br r=b i)
  (fc:UK w WF 1->K'[X]) (F:Wa (Polynomial K'))
  (heq:F=∑ e,cC (fc e)*ucS e.1) (height:UT q F<=H)
  (ADE:Irreducible F) (slope:F.natDegree=1) (inv:ADM F=0)
  (A5d:AAE w F<=WF) (hwf:w-1<=WF)
  (Ai0:Irreducible (AZy F)) (total:totalDegree F=5)
  (Uu:(F.coeff 1).natDegree=4) (AY6:∀ j,(F.coeff j).natDegree<=5)
  (ord:∀ i,AHM (localized (x i) (y i) fc) (k i))
  (ATb:∀ i,∃ a b,a+b=k i/\AVm (localized (x i) (y i) fc) a b≠0)
  (AsU:∀ r,k (reg r)=2) (AsA:∀ r,yN (F.coeff 1) (x (reg r))≠0)
  (AN3:(∑ i,Fintype.card (sS (m i) s q T))+
    (∑ r,Fintype.card (ubo.ATL (m (reg r)) s (br r) J (T+s*H)))+
    Fintype.card (AMF w (W-AAE w F) (s-1) q (T-UT q F) (J-5))<
   Fintype.card (AMF w W s q T J)+
    (∑ i,Fintype.card (sS (m i-k i) (s-1) q (T-H)))):
  ∃ (Q:Nd (Polynomial K')) (E:Finset K'),Q≠0/\Q.natDegree<=J+4*s/\
   E.card<=Fintype.card R'*H/\(∀ j a,((Q.coeff j).coeff a).natDegree<=T+s*H)/\
   Vi Q w+2*extra*AIv.card<=W+s*(WF-(w-1))/\
   (∀ i,ALw (m i) (k i) s<=YJ Q (x i) (y i)+(if i∈AIv then 2*extra else 0))/\
   ∀ z ∉ E,∀ (P:K'[X]) (Az:Finset I'),P.natDegree<=w->ABm (ZG F z) P=0 ->
    (∀ i,i∈Az↔P.eval (x i)=(y i).eval z) ->
    W<(∑ i,if i∈Az then 2*m i else 2*b i) ->
    BCHKSSubstitutionVanish.triEval Q z P=0:=by
 let JB:=W/(w-1)
 have BmV:Fintype.card (Aua Empty s JB T H Empty.elim)=0:=by
  simp only[Aua,Fintype.card_sigma,Fintype.sum_empty]
 have BmU:Fintype.card (AyE Empty s JB T H Empty.elim Empty.elim)=0:=by
  simp only[AyE,Fintype.card_sigma,Fintype.sum_empty]
 have hae:
   (∑ i,Fintype.card (sS (m i) s q T))+
    (∑ r,Fintype.card (ubo.ATL (m (reg r)) s (br r) J (T+s*H)))+
    Fintype.card (Aua Empty s JB T H Empty.elim)+
    Fintype.card (AMF w (W-AAE w F) (s-1) q (T-UT q F) (J-5))<
   Fintype.card (AMF w W s q T J)+
    (∑ i,Fintype.card (sS (m i-k i) (s-1) q (T-H)))+
    Fintype.card (AyE Empty s JB T H Empty.elim Empty.elim):=by
  rw[BmV,BmU,add_zero,add_zero]
  exact AN3
 obtain ⟨u,v,n,td,pr,re,_⟩:=interpolate hw hs hH (le_refl JB) x y hy k m reg
  (Empty.elim:Empty->I') br Empty.elim fc F heq height ADE slope inv Ai0 total AY6 ord ATb
  Empty.elim Empty.elim Empty.elim (fun x=>x.elim) (fun x=>x.elim)
  (fun x=>x.elim) (fun x=>x.elim) hae
 have deg:=udj.uq4 F (source q T u) s J (AY6 0) Uu.le td
 exact urR hw hs x y reg (Empty.elim:Empty->I')
  AIv extra k m b br Empty.elim Empty.elim cover (fun i hi=>Or.inl (marks i hi))
  fc F heq height ADE slope inv A5d hwf Uu ord AsU AsA
  u v n deg pr re Empty.elim (fun x=>x.elim) (fun x=>x.elim)
private theorem un7 {Kc Kl:I->K} {q:ℕ}
  (f:Model Kc Kl q) (T H:ℕ) (US:∀ i,f.k i<=3):
  let AVE:=Finset.univ.filter fun i:I=>f.k i=2/\i ∉ regular f
  (∑ i:I,uc6 q T H (jQ f i) (f.k i))=
   uhE q T H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card AVE.card:=by
 dsimp only
 let s0:=Finset.univ.filter fun i:I=>f.k i=0
 let s1:=Finset.univ.filter fun i:I=>f.k i=1
 let s2e:=Finset.univ.filter fun i:I=>f.k i=2/\i ∉ regular f
 let s2r:=regular f
 let s3:=Finset.univ.filter fun i:I=>f.k i=3
 have AoV:∀ i:I,
   uc6 q T H (jQ f i) (f.k i)=
   (if i∈s0 then uc6 q T H 10199 0 else 0)+
   (if i∈s1 then uc6 q T H 10197 1 else 0)+
   (if i∈s2e then uc6 q T H 10195 2 else 0)+
   (if i∈s2r then uc6 q T H 10428 2 else 0)+
   (if i∈s3 then uc6 q T H 13463 3 else 0):=by
  intro i
  have hk:=US i
  have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=>h (Finset.mem_filter.mp hr).2.1
  interval_cases hki:f.k i
  .have nr:=notreg (by decide);simp[s0,s1,s2e,s2r,s3,hki,nr,jQ]
  .have nr:=notreg (by decide);simp[s0,s1,s2e,s2r,s3,hki,nr,jQ]
  .by_cases hr:i∈regular f<;>simp[s0,s1,s2e,s2r,s3,hki,hr,jQ]
  .have nr:=notreg (by decide);simp[s0,s1,s2e,s2r,s3,hki,nr,jQ]
 simp only[AoV,Finset.sum_add_distrib,<-Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
 rfl
private theorem un6 {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q)
  (US:∀ i,f.k i<=3) (ACs:5242874<=f.WF) (ALl:f.WF<=5693150)
  (Az:Finset I) (many:ACO<=Az.card) (ACC:three f ⊆ Az)
  (BJ1:0<=VJ f.WF f.k Az):
  ufJ f<∑ i:I,if i∈Az then 2*jQ f i else 2*ufg f i:=by
 have A4x (i:I):
   ((if i∈Az then 2*jQ f i else 2*ufg f i:ℕ):ℤ)=
    (if i∈regular f then (466:ℤ) else 0)+
    (if i∈three f then (6536:ℤ) else 0)+
    (if i∈Az then (20390:ℤ)+(if f.k i=0 then 8 else 0)+(if f.k i=1 then 4 else 0) else 0):=by
  have hk:=US i
  have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=>h (Finset.mem_filter.mp hr).2.1
  by_cases hA:i∈Az
  .interval_cases hki:f.k i
   .have nr:=notreg (by decide);simp[hA,nr,three,hki,jQ]
   .have nr:=notreg (by decide);simp[hA,nr,three,hki,jQ]
   .by_cases hr:i∈regular f<;>simp[hA,hr,three,hki,jQ]
   .have nr:=notreg (by decide);simp[hA,nr,three,hki,jQ]
  .have n3:i ∉ three f:=fun h3=>hA (ACC h3)
   by_cases hr:i∈regular f<;>simp[hA,hr,n3,ufg]
 have ACa:((∑ i:I,if i∈Az then 2*jQ f i else 2*ufg f i:ℕ):ℤ)=
   466*((regular f).card:ℤ)+6536*((three f).card:ℤ)+20390*(Az.card:ℤ)+
   8*((Az.filter fun i=>f.k i=0).card:ℤ)+
   4*((Az.filter fun i=>f.k i=1).card:ℤ):=by
  rw[Nat.cast_sum]
  simp only[A4x,Finset.sum_add_distrib,<-Finset.sum_filter,
   Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
  ring
 have ha3:(Az.filter fun i=>3<=f.k i).card=(three f).card:=by
  have heq:(Az.filter fun i=>3<=f.k i)=three f:=by
   ext i
   simp only[Finset.mem_filter,three,Finset.mem_univ,true_and]
   have hk:=US i
   constructor
   .intro h;omega
   .intro h;exact ⟨ACC (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩),by omega⟩
  rw[heq]
 have EYR:(Az.filter fun i=>f.k i=0).card+(Az.filter fun i=>f.k i=1).card+
   (Az.filter fun i=>f.k i=2).card+(Az.filter fun i=>3<=f.k i).card=Az.card:=by
  have hp:∀ i∈Az,
    (if f.k i=0 then 1 else 0)+(if f.k i=1 then 1 else 0)+
    (if f.k i=2 then 1 else 0)+(if 3<=f.k i then 1 else 0)=1:=by
   intro i _;have:=US i;interval_cases f.k i<;>decide
  have hs:=Finset.sum_congr (s₁:=Az) rfl hp
  simp only[Finset.sum_add_distrib,Finset.sum_ite,Finset.sum_const_zero,add_zero,
   Finset.sum_const,smul_eq_mul,mul_one] at hs
  exact hs
 have hG:VJ f.WF f.k Az=
   (f.WF:ℤ)-1048574+((Az.filter fun i=>f.k i=0).card:ℤ) -
    ((Az.filter fun i=>f.k i=1).card:ℤ)-3*((Az.filter fun i=>f.k i=2).card:ℤ) -
    5*((three f).card:ℤ):=by
  unfold VJ
  rw[ha3,show ((wY-1:ℕ):ℤ)=1048574 by decide]
  push_cast
  ring
 have hW:(ufJ f:ℤ)=
   20390*ACO-1+466*((regular f).card:ℤ)+
    2*(235680-((f.WF-5242874:ℕ):ℤ))+6540*((three f).card:ℤ):=by
  unfold ufJ ACO
  omega
 apply Int.ofNat_lt.mp
 rw[ACa,hW]
 rw[hG] at BJ1
 change (ACO:ℕ)<=Az.card at many
 have hA:(1476660:ℤ)<=(Az.card:ℤ):=by exact_mod_cast many
 have EYU:((Az.filter fun i=>f.k i=0).card:ℤ)+
   ((Az.filter fun i=>f.k i=1).card:ℤ)+((Az.filter fun i=>f.k i=2).card:ℤ)+
   ((three f).card:ℤ)=(Az.card:ℤ):=by
  rw[<-ha3];exact_mod_cast EYR
 have Ciw:(ACO:ℤ)=1476660:=rfl
 rw[Ciw]
 have EeJ:((f.WF-5242874:ℕ):ℤ)=(f.WF:ℤ)-5242874:=by omega
 rw[EeJ]
 linarith only[BJ1,hA,EYU]
private theorem usE (wf nr Lc:ℕ) (CjP:5242874<=wf) (CjO:wf<=5693150)
  (hnr:2097152-243800-289412<=nr):
  let W:=20390*1476660+466*nr+2*235680+6540*Lc-2*(wf-5242874)-1
  1048575*29408<=W/\1048575*29403<=W-wf/\wf<=W:=by
 dsimp only;omega
private theorem usF (wf nr Lc Wq:ℕ) (CjP:5242874<=wf) (CjO:wf<=5693150)
  (EZt:Lc<=96471)
  (hwt:Wq+466*nr<=
   (20390*1476660+466*nr+2*235680+6540*Lc-2*(wf-5242874)-1)+
    2483*(wf-1048574)):
  Wq<=42272070755:=by
 omega
theorem usB {Kc Kl:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model Kc Kl q) (ACs:5242874<=f.WF) (ALl:f.WF<=5693150)
  (height:UT q f.F<=42*q) (US:∀ i,f.k i<=3)
  (h3:count f.k 3<=f.WF-5242874)
  (EOP:count f.k 0+count f.k 1<=243800+2*count f.k 3)
  (BdH:(Finset.univ.filter fun i:I=>f.k i=2/\i ∉ regular f).card+
   3*(three f).card<=289412)
  (A9d:(three f).card<=96471)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (deg:∀ z∈S,(P z).natDegree<=wY)
  (van:∀ z∈S,ABm (ZG f.F z) (P z)=0)
  (many:∀ z∈S,ACO<=(Az z).card)
  (agree:∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=Kc i+z^q*Kl i)
  (ACC:∀ z∈S,three f ⊆ Az z)
  (BJ1:∀ z∈S,0<=VJ f.WF f.k (Az z))
  (BbC:∀ z∈S,VJ f.WF f.k (Az z)<=92899):
  uj2 Kc Kl q S P Az \/
   (1000*(f.WF-5242874)+1360*(count f.k 0+count f.k 1)<=334947000+1053*count f.k 3):=by
 let AVE:=Finset.univ.filter fun i:I=>f.k i=2/\i ∉ regular f
 have BGV:(three f).card=count f.k 3:=rfl
 have AoV:count f.k 0+count f.k 1+count f.k 3+(regular f).card+AVE.card=2097152:=by
  have hp:∀ i:I,
    (if f.k i=0 then 1 else 0)+(if f.k i=1 then 1 else 0)+
    (if f.k i=3 then 1 else 0)+(if i∈regular f then 1 else 0)+
    (if f.k i=2/\i ∉ regular f then 1 else 0)=1:=by
   intro i
   have hk:=US i
   have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=>h (Finset.mem_filter.mp hr).2.1
   interval_cases hki:f.k i
   .simp[notreg (by decide)]
   .simp[notreg (by decide)]
   .by_cases hr:i∈regular f<;>simp[hr]
   .simp[notreg (by decide)]
  have hs:=Finset.sum_congr (s₁:=Finset.univ) rfl (fun i (_:i∈Finset.univ)=>hp i)
  simp only[Finset.sum_add_distrib,Finset.sum_ite,Finset.sum_const_zero,add_zero,
   Finset.sum_const,smul_eq_mul,mul_one,Finset.card_univ,BinaryLargeGap.AsL] at hs
  have BLY:(Finset.univ.filter fun i:I=>i∈regular f)=regular f:=by ext i;simp
  rw[BLY] at hs
  exact hs
 by_cases A4y:ulO q (f.WF-5242874:ℕ) (count f.k 0) (count f.k 1) (count f.k 3) AVE.card
 .left
  let H:=UT q f.F
  let T:=655299148*q
  let W:=ufJ f
  have BHB:(W:ℤ)=
    20390*ACO-1+466*((regular f).card:ℤ)+
    2*(235680-((f.WF-5242874:ℕ):ℤ))+6540*(count f.k 3:ℤ):=by
   dsimp only[W,ufJ,ACO]
   rw[BGV]
   omega
  have Bo8:((f.WF-5242874:ℕ):ℤ)+5242874=(f.WF:ℤ):=by omega
  have hp0:0<ueB q W f.WF 0 (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card AVE.card:=by
   have he:=unk q hq false (f.WF-5242874:ℕ) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card AVE.card AoV
   rw[ite_eq_right Bool.false_ne_true,zero_mul,<-BHB,Bo8] at he
   exact he.symm ▸ A4y.1
  have hp1:0<ueB q W f.WF (42*q) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card AVE.card:=by
   have he:=unk q hq true (f.WF-5242874:ℕ) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card AVE.card AoV
   rw[ite_eq_left rfl,<-BHB,Bo8] at he
   exact he.symm ▸ A4y.2
  have AGG:0<ueB q W f.WF H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card AVE.card:=
   usC q W f.WF H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card AVE.card
    (by rcases hq with rfl | rfl<;>decide) height hp0 hp1
  have hT:H<=T:=height.trans (Nat.mul_le_mul_right q (by decide))
  have EXe:AVE.card+3*count f.k 3<=289412:=by rw[<-BGV];exact BdH
  have ByC:2097152-243800-289412<=(regular f).card:=by omega
  obtain ⟨hsr,hcr,hWle⟩:=usE f.WF (regular f).card (three f).card ACs ALl ByC
  have hrt:q*29408<=T+1:=by rcases hq with rfl | rfl<;>decide
  have hrc:q*29403<=T-H+1:=by rcases hq with rfl | rfl<;>omega
  have AxE (i:I):
    uc6 q T H (jQ f i) (f.k i)=
     (Fintype.card (sS (jQ f i) 2483 q T):ℤ) -
      Fintype.card (sS (jQ f i-f.k i) 2482 q (T-H)):=by
   have hd:jQ f i<=13463:=by unfold jQ;split_ifs<;>omega
   have hr1:q*(2483+2*jQ f i)<=T+1:=by rcases hq with rfl | rfl<;>omega
   have hr2:q*(2482+2*(jQ f i-f.k i))<=T-H+1:=by
    have:=Nat.sub_le (jQ f i) (f.k i)
    rcases hq with rfl | rfl<;>omega
   have a:=udb (jQ f i) 2483 q T hr1
   have b:=udb (jQ f i-f.k i) 2482 q (T-H) hr2
   unfold uc6
   zify [hT] at a b
   linarith only[a,b]
  have BPj:=(uki wY W 2483 q T 29408 (by decide) hsr).1
  have BY0:=(uki wY (W-f.WF) 2482 q (T-H) 29403 (by decide) hcr).2
  have hse:=un8 W q T hsr hrt
  have hce:=un5 W f.WF q T H hWle hT hcr hrc
  let R:=↥(regular f)
  have BO6:Fintype.card R=(regular f).card:=Fintype.card_coe _
  have hRdepth (r:R):jQ f r.val=10428:=by
   have hr:=(Finset.mem_filter.mp r.property).2.1
   simp[jQ,hr,r.property]
  have B4t:
    (∑ r:R,Fintype.card (ubo.ATL (jQ f r.val) 2483 233 29408 (T+2483*H)))=
     (regular f).card*(AEF 10428 2483 233 29408*(T+2483*H+1)):=by
   exact uvr 10428 2483 233 29408 (T+2483*H) (by decide)
    (by decide) _ (fun r:R=>jQ f r.val) BO6 hRdepth
  have A5i:
    (∑ i,Fintype.card (sS (jQ f i) 2483 q T))+
     (∑ r:R,Fintype.card (ubo.ATL (jQ f r.val) 2483 233 29408 (T+2483*H)))+
     Fintype.card (AMF wY (W-AAE wY f.F) 2482 q (T-H) 29403)<
    Fintype.card (AMF wY W 2483 q T 29408)+
     ∑ i,Fintype.card (sS (jQ f i-f.k i) 2482 q (T-H)):=by
   rw[f.fw,B4t]
   have ASi:(AUh wY (W-f.WF) 2482 q (T-H) 29403 2:ℤ)+
     2*((∑ i,uc6 q T H (jQ f i) (f.k i))+
      ((regular f).card:ℤ)*(AEF 10428 2483 233 29408:ℤ)*((T:ℤ)+2483*H+1))<
     (AUh wY W 2483 q T 29408 1:ℤ):=by
    rw[un7 f T H US]
    change (AUh 1048575 (W-f.WF) 2482 q (T-H) 29403 2:ℤ)+_<
     (AUh 1048575 W 2483 q T 29408 1:ℤ)
    rw[hse,hce]
    unfold ueB at AGG
    dsimp only[T,H,W,AVE] at AGG ⊢
    linarith only[AGG]
   simp only[AxE,Finset.sum_sub_distrib,<-Nat.cast_sum] at ASi
   have BHC:(((regular f).card*(AEF 10428 2483 233 29408*(T+2483*H+1)):ℕ):ℤ)=
     ((regular f).card:ℤ)*(AEF 10428 2483 233 29408:ℤ)*((T:ℤ)+2483*H+1):=by
    push_cast;ring
   omega
  obtain ⟨Q,E,qn,qd,ZJ,BCL,wt,ord,roots⟩:=usG
   (w:=wY) (W:=W) (WF:=f.WF) (s:=2483) (q:=q) (T:=T) (H:=H) (J:=29408)
   (by decide) (by decide) hT BinaryIRSProfile.domain (Tg Kc Kl q)
   (ubx.ugF Kc Kl q) f.k (jQ f) (ufg f)
   (Subtype.val:R->I) (fun _=>233) (regular f) 233
   (fun i hi=>⟨⟨i,hi⟩,rfl,rfl⟩)
   (fun i hi=>by
    by_cases hr:i∈regular f
    .exact ⟨⟨i,hr⟩,rfl,by simp[ufg,hr]⟩
    .exact (hi (by simp[ufg,hr])).elim)
   f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.fw.le f.lower f.BCh
   (urD f.F f.slope (f.degree 0) f.Uu) f.Uu f.degree f.ord f.ATb
   (fun r=>(Finset.mem_filter.mp r.property).2.1)
   (fun r=>(Finset.mem_filter.mp r.property).2.2) A5i
  have B5C:E.card<=2097152*(42*q):=by
   have Bdq:Fintype.card R<=2097152:=by
    rw[BO6];exact (Finset.card_le_univ _).trans (le_of_eq BinaryLargeGap.AsL)
   exact ZJ.trans (Nat.mul_le_mul Bdq height)
  have Bhh:∀ j a,((Q.coeff j).coeff a).natDegree<=655403434*q:=by
   intro j a
   have:T+2483*H<=655403434*q:=by dsimp only[T,H];omega
   exact (BCL j a).trans this
  have Bhi:Vi Q wY<=42272070755:=by
   have h1:Vi Q wY+466*(regular f).card<=
     W+2483*(f.WF-1048574):=by simpa only [show wY-1=1048574 by decide] using wt
   exact usF f.WF (regular f).card (three f).card (Vi Q wY) ACs ALl A9d h1
  have Bhg:∀ z∈S,z ∉ E->BCHKSSubstitutionVanish.triEval Q z (P z)=0:=by
   intro z hz he
   exact roots z he (P z) (Az z) (deg z hz) (van z hz)
    (fun i=>by rw[udz];exact agree z hz i)
    (un6 f US ACs ALl (Az z) (many z hz) (ACC z hz) (BJ1 z hz))
  have BiU:∀ z∈S,(Vi Q wY:ℤ) -
    (∑ i∈Az z,(YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i):ℤ))+
    2*(10198:ℤ)*((Az z).card-(ACO:ℤ))<=230482419:=by
   intro z hz
   have hsite (i:I):
     (20396:ℤ)+2481*ucU.charge (f.k i)+
      (if i∈three f then (6540:ℤ) else 0)<=
      YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i):=by
    have o:=ord i
    have hk:=US i
    have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=>h (Finset.mem_filter.mp hr).2.1
    unfold ALw jQ at o
    unfold ucU.charge
    rw[min_eq_left hk]
    interval_cases h:f.k i
    .have nr:=notreg (by decide);simp[h,nr,three] at o ⊢;omega
    .have nr:=notreg (by decide);simp[h,nr,three] at o ⊢;omega
    .by_cases hr:i∈regular f<;>simp[h,hr,three] at o ⊢<;>omega
    .have nr:=notreg (by decide);simp[h,nr,three] at o ⊢;omega
   have A02:=Finset.sum_le_sum (fun i (_:i∈Az z)=>hsite i)
   rw[Finset.sum_add_distrib,Finset.sum_add_distrib,<-Finset.sum_filter,
    Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr (ACC z hz),
    Finset.sum_const,Finset.sum_const,<-Finset.mul_sum] at A02
   simp only[nsmul_eq_mul] at A02
   have hcg:=urQ f US (Az z)
   have hgg:=BbC z hz
   rw[<-hcg] at hgg
   have hfl:wY-1<=f.WF:=f.lower
   have BbD:(Vi Q wY:ℤ)+466*((regular f).card:ℤ)<=
     (20390*ACO-1+466*((regular f).card:ℤ)+
      2*(235680-((f.WF-5242874:ℕ):ℤ))+6540*((three f).card:ℤ))+
     2483*((f.WF:ℤ)-1048574):=by
    have:=Int.ofNat_le.mpr wt
    push_cast [Nat.cast_sub hfl] at this
    rw[BHB,<-BGV,show ((wY-1:ℕ):ℤ)=1048574 by decide] at this
    linarith only[this]
   push_cast at A02 ⊢
   change _<=(230482419:ℤ)
   dsimp only[ACO] at BbD ⊢
   omega
  exact ⟨Q,E,qn,qd.trans (by decide),B5C,Bhh,Bhi,Bhg,BiU⟩
 .right
  exact usD q hq (f.WF-5242874) (count f.k 0) (count f.k 1) (count f.k 3) AVE.card h3 A9d A4y
end uAZB
end ProximityPrize.SubmissionBinaryLower.ueX
end
end UnitGroupOfGateMiddle41
section UnitBetaKernelZeroMiddleProfile
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.DzU
open ubY ubQ uby
open scoped Classical
noncomputable def tax (D:Mt):ℕ:=(Px (D.gj 2)).natDegree
noncomputable def yY (D:Mt):ℕ:=ucu.sK D
noncomputable def BW8 (D:Mt):ℕ:=(uui D).card
theorem u0L (D:Mt):BW8 D<=D.n1:=by
 change (uui D).card<=_
 unfold uui Mt.n1
 apply Finset.card_le_card
 intro i hi
 exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2.1⟩
end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.DzU
end UnitBetaKernelZeroMiddleProfile
