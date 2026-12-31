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
private def _cfg : UgZCore.Cfg :=
  ⟨6200,2600,1063,1518,357,17917,28317,30630848131,430090615,435746292,435855492,5936200000000000000,true,185688942117,3,⟨true,1325,10951772950,179,105,427900,13617025792,24566701590,0,0⟩,⟨true,1325,10951772950,179,105,427900,13617025792,42325997283,0,0⟩,46595759,477990942522,2931022900,501209291992166150,6476269751671993893600,59062238823033376450,56326199402200,3811062102900,46567443,477584051308,2927642900,500782636097533543,6469225559547073167208,58980315032943481450,56248070704800,3805203437100,81944616000,415104864363150,81918911100,414943036959750,81890056000,414743216254850,92581744803,490668436499762,92490996410,490030626698410,115569253416,666149874863778,115463242009,665343146488610,131757876321,798968326330388,131604763230,797730161831130⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, uA6M, uA6L, uA6K, (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 21513613275 2600 21508370400 2599 22768137151 (-2126) 910 (-1412) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-6057808621895696279986) 20291112844850276 50288719807357780 25142114019029980 (-23285481246147526) 463289903562512 (-1472758979857100) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-6058061416757498881820) 20291111121854885 50288981692188580 25142378039138180 (-23283665100367270) 462191276838814 (-1472867302644400) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-6058445542373221799720) 20291002799067585 50289247569748580 25142643916698180 (-23283778904967270) 462367861558814 (-1472650532009800) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-12115617229890613179200) 40582225643133109 100577439499305558 50284227980360158 (-46570962438856048) 926579806061164 (-2945517956334200) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-12116122819614218382868) 40582222197142327 100577963268967158 50284756020576558 (-46567330147295536) 924382552613768 (-2945734601908800) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-12116891070845664218668) 40582005551567727 100578495024087158 50285287775696558 (-46567557756495536) 924735722053768 (-2945301060639600) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤533485) (ec:E+3*n₃≤292844)
  (tight42:1000*t+1317*(n₀+n₁)≤323375000+1145*n₃) (upper:t≤430661) (ht:tau≤t)
  (row:298584*1000000≤1000000*t+2478426*n₀+1239127*n₁-1147673*n₃-72576*tau+22780*E):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 · apply UgZCore.aw1_of_check _aw; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · apply UgZCore.aw2_of_check _aw; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm10]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   · rw [UgZCore.rawMargin_of_check _rm20]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm11]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   · rw [UgZCore.rawMargin_of_check _rm21]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm12]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   · rw [UgZCore.rawMargin_of_check _rm22]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
theorem ugZ {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5673535) (n3:(three f).card≤97615)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<85001)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):= UgZ7VCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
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
theorem uDcz {p:K[X]} (hn:p≠0):umZ p≠0:=
 C_ne_zero.mpr ((Polynomial.map_ne_zero_iff C_injective).mpr hn)
theorem uDc0 (p:K[X]) (hn:p≠0) (w:ℕ):
  ubm (umZ p) w=p.natDegree:=by
 rw[show umZ p=C (p.map C) from rfl,weight_C]
 ·exact natDegree_map_eq_of_injective C_injective p
 ·exact (Polynomial.map_ne_zero_iff C_injective).mpr hn
theorem uBN6 (p:K[X]) (z:K) (P:K[X]):
  BCHKSSubstitutionVanish.triEval (umZ p) z P=p:=by
 rw[←uiw.uAP2]
 have h:(evalRingHom z).comp C=RingHom.id K:=by ext c;simp
 simp[umZ,uiw.triEvalHom,Polynomial.map_map,h]
theorem uDcy (p:K[X]) {a:K} (away:p.eval a≠0) (y:K[X]):
  lineOrd (umZ p) a y=0:=by
 have ev:evalXAt (umZ p) a=C (C (p.eval a)):=by
  simp[evalXAt,umZ,eval_map,eval₂_at_apply]
 have ne:evalXAt (umZ p) a≠0:=by rw[ev];simpa using away
 exact Nat.eq_zero_of_le_zero ((uAh0 a y ne).trans_eq (natDegree_C _))
theorem uAsO (p:K[X]) (a:K) (away:p.eval a≠0):
  IsCoprime ((X:K[X])-C a) p:=by
 apply (irreducible_X_sub_C a).coprime_iff_not_dvd.mpr
 exact fun h=> away (dvd_iff_isRoot.mp h)
theorem uCCJ (p:K[X]) (pn:p≠0) (x:I↪K) (S:Finset I)
  (b n w cap seed:ℕ) (away: ∀ i,p.eval (x i)≠0) (Q:Tri) (qn:Q≠0)
  (qreg:locator x S b∣Q) (qext:umZ (p^n)∣Q)
  (qw:ubm Q w≤cap+n*p.natDegree)
  (qz: ∀ j a,((Q.coeff j).coeff a).natDegree≤ seed):
  ∃ U:Tri,U≠0∧Q=locator x S b*umZ (p^n)*U ∧
   U.natDegree≤Q.natDegree∧ubm U w+2*b*S.card≤ cap ∧
   (∀ j a,((U.coeff j).coeff a).natDegree≤ seed) ∧
   (∀ i (y:K[X]),lineOrd Q (x i) y≤(if i∈S then 2*b else 0)+lineOrd U (x i) y) ∧
   ∀ (z:K) (P:K[X]),BCHKSSubstitutionVanish.triEval Q z P=0→BCHKSSubstitutionVanish.triEval U z P=0:=by
 classical
 have co:IsCoprime (locator x S b) (umZ (p^n)):=by
  apply IsCoprime.prod_left
  intro i hi
  have h:=((uAsO p (x i) (away i)).pow (m:=2*b) (n:=n)).map umZ
  simpa [umZ,fibre] using h
 obtain ⟨U,eq⟩:=co.mul_dvd qreg qext
 have un:U≠0:=fun h=> qn (by rw[eq,h,mul_zero])
 have en:=uDcz (pow_ne_zero n pn)
 have ln:=loc_ne x S b
 have both:=mul_ne_zero ln en
 refine ⟨U,un,eq,?_,?_,u8K Q _ U qn eq _ qz,?_,?_⟩
 ·rw[eq,natDegree_mul both un];omega
 ·rw[eq,uwM _ _ _ both un,uwM _ _ _ ln en,
   uAQC,uDc0 _ (pow_ne_zero n pn),natDegree_pow] at qw
  omega
 ·intro i y
  rw[eq,u7g both un,u7g ln en,uDcy (p^n) (by simpa using pow_ne_zero n (away i)) y,add_zero]
  exact Nat.add_le_add_right (ord_le x S b i y) _
 ·intro z P root
  rw[eq,uiw.u89,uiw.u89,uBN6] at root
  exact (mul_eq_zero.mp root).resolve_left (mul_ne_zero (curve_ne x S b z P) (pow_ne_zero n pn))
theorem uD2P [Fintype I] (x:I↪K) (p Q:K[X]) (pn:p≠0)
  (away: ∀ i,p.eval (x i)≠0) (n:ℕ) (m:I→ℕ)
  (old: ∀ i,(X-C (x i))^(m i)∣Q) (extra:p^n∣Q)
  (budget:Q.natDegree<(∑ i,m i)+n*p.natDegree):Q=0:=by
 classical
 obtain ⟨U,eq⟩:=extra
 by_contra qn
 have un:U≠0:=fun h=> qn (by rw[eq,h,mul_zero])
 have each (i:I):(X-C (x i))^(m i)∣U:=by
  have h:=(uAsO p (x i) (away i)).pow (m:=m i) (n:=n)
  apply h.dvd_of_dvd_mul_left
  exact eq ▸ old i
 rw[eq,natDegree_mul (pow_ne_zero n pn) un,natDegree_pow] at budget
 exact un (ueP.uAYC x U m each (by omega))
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
theorem uCMt (F G:ContactPoly (Polynomial K)) (rho:K[X]) (z:K)
  (P:K[X]) (s n:ℕ) (hf:F.natDegree≤1) (hg:G.natDegree≤ s)
  (onF:evalContact (ubu F z) P=0)
  (un:IsCoprime rho (((ubu F z).coeff 1).eval P))
  (div:umZ (rho^n)∣resultant F G 1 s):
  rho^n∣evalContact (ubu G z) P:=by
 obtain ⟨v,hv⟩:=div
 let φ:=Polynomial.mapRingHom (Polynomial.mapRingHom (evalRingHom z))
 have h:=congrArg (fun Q=> (φ Q).eval P) hv
 have hspec:(φ (resultant F G 1 s)).eval P =
   ((ubu F z).coeff 1).eval P^s*evalContact (ubu G z) P:=by
  rw[←Polynomial.resultant_map_map F G 1 s φ]
  exact ul7.uzM (ubu F z) (ubu G z) P s
   (natDegree_map_le.trans hf) (natDegree_map_le.trans hg) onF
 change (φ (resultant F G 1 s)).eval P=(φ (umZ (rho^n)*v)).eval P at h
 rw[hspec,map_mul,eval_mul] at h
 change _=BCHKSSubstitutionVanish.triEval (umZ (rho^n)) z P*_ at h
 rw[uBN6] at h
 exact un.pow.dvd_of_dvd_mul_left ⟨_,h⟩
theorem uBXK {w W WF s q T H J:ℕ}
  (hw:1< w) (hs:1≤ s)
  (x:I↪K) (y:I→ K[X]) (reg:R→ I) (ex:E→ I)
  (k m b:I→ℕ) (br regularPrimary:R→ℕ) (be er:E→ℕ)
  (mark: ∀ i,b i≠0 →
   (∃ r:R,reg r=i∧br r=b i)∨(∃ r:E,ex r=i∧be r=b i))
  (fc:KerDIdx w WF 1→ K[X]) (F:ContactPoly (Polynomial K))
  (heq:F=∑ e,cC (fc e)*ucS e.1) (height:mixed q F≤ H)
  (irr:Irreducible F) (slope:F.natDegree=1) (inv:contactDeriv F=0)
  (quartic:(F.coeff 1).natDegree=4)
  (ord: ∀ i,twOrdGE (localized (x i) (y i) fc) (k i))
  (testOrder: ∀ r,2*regularPrimary r+3*s≤ resultantOrder (m (reg r)) (k (reg r)) s)
  (regForm: ∀ r,ordinateHom (x (reg r)) (y (reg r)) (F.coeff 1)=
   monomial 4 (und.quartic F (x (reg r))))
  (regF: ∀ r,evalXAt (F.coeff 1) (x (reg r))≠0)
  (u:Global K w W s q T) (v:Aux K m k s 1 q T H)
  (rho:K[X]) (pn:rho≠0) (away: ∀ i,rho.eval (x i)≠0) (extra:ℕ)
  (qext:umZ (rho^extra)∣resultant F (source q T u) 1 s)
  (proper:resultant F (source q T u) 1 s≠0)
  (qcap:(resultant F (source q T u) 1 s).natDegree≤ J+4*s)
  (primary: ∀ i,twOrdGE (localized (x i) (y i) (decode (width q T) u)-
    localized (x i) (y i) fc*multiplier (decode (localWidth q (T-H)) (v i))) (m i))
  (regTests: ∀ r,∀ l< br r,∀ j,2*regularPrimary r+3*s≤2*l+j→j≤ J+4*s →
   ((ubo.phi F (x (reg r)) (y (reg r)) u).coeff j).coeff (2*l)=0)
  (L:E→ Fibre K)
  (exForm: ∀ r,(localized (x (ex r)) (y (ex r)) fc).coeff 0=
   (X:Fibre K)^(er r)*L r)
  (exTests: ∀ r,remainderConditions (localized (x (ex r)) (y (ex r)) fc)
   ((X:Fibre K)^(er r)) (L r) (be r) (ug8.localSource (x (ex r)) (y (ex r)) u)):
  ∃ excluded:Finset K,excluded.card≤ Fintype.card R*H ∧
   (∀ j a,(((resultant F (source q T u) 1 s).coeff j).coeff a).natDegree≤ T+s*H) ∧
   (∀ i,OrdGE (resultant F (source q T u) 1 s) (x i) (y i) (resultantOrder (m i) (k i) s)) ∧
   ∀ z∉excluded,∀ P:K[X],P.natDegree≤ w→evalContact (ubu F z) P=0 →
    IsCoprime rho (((ubu F z).coeff 1).eval P) →
    W<(∑ i,if P.eval (x i)=(y i).eval z then 2*m i else 2*b i)+extra*rho.natDegree →
    triEval (resultant F (source q T u) 1 s) z P=0:=by
 classical
 let G:=source q T u
 let Q:=resultant F G 1 s
 have hw0:0< w:=by omega
 obtain ⟨Gi,Gs,Gw,Gz⟩:=unI hw0 u
 have Ftop:F.coeff 1≠0:=by rw[←slope,coeff_natDegree];exact leadingCoeff_ne_zero.mpr irr.ne_zero
 have ordR (i:I):OrdGE Q (x i) (y i) (resultantOrder (m i) (k i) s):=by
  change OrdGE (resultant F G 1 s) (x i) (y i) _
  rw[heq]
  have p:=u2Y hw0 hs (x i) (y i) fc (decode (width q T) u)
   (decode (localWidth q (T-H)) (v i)) (heq ▸ Ftop) (ord i) (primary i)
  simpa only [G,source,resultantOrder] using p
 have regOrd (r:R):OrdGE Q (x (reg r)) (y (reg r)) (2*regularPrimary r+3*s):=by
  intro a j small
  exact ordR (reg r) a j (small.trans_le (testOrder r))
 obtain ⟨excluded,count,safe⟩:=u1O.excluded F q H height
  (fun r:R=> x (reg r)) Finset.univ
  (fun r _=> u1O.uAVn F _ _ (regF r) (regForm r))
 have loc (r:R):C ((X:(Polynomial K)[X])-C (C (x (reg r))))^(2*br r)∣Q:=by
  apply ut1.u5O F G (x (reg r)) (y (reg r)) (regularPrimary r) (br r) s J
   slope.le Gs inv Gi _ qcap (regOrd r) (regTests r)
  rintro ⟨a,h⟩
  exact regF r (by simp[evalXAt,h])
 have zcap (j a:ℕ):((Q.coeff j).coeff a).natDegree≤ T+s*H:=by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  by_contra ne
  have h:=ubo.uv9 F G q H T s height Gz a j n ne
  simp only[Nat.zero_mul,Nat.zero_add,Nat.one_mul] at h
  omega
 refine ⟨excluded,by simpa only [Finset.card_univ] using count,zcap,ordR,?_⟩
 intro z hz P pd onF units load
 let n (i:I):=if P.eval (x i)=(y i).eval z then 2*m i else 2*b i
 have pow (i:I):(X-C (x i))^(n i)∣evalContact (ubu G z) P:=by
  by_cases h:P.eval (x i)=(y i).eval z
  ·simp only[n,ite_eq_left h]
   exact urK.fitted (x i) (y i) z P fc (decode (width q T) u)
    (multiplier (decode (localWidth q (T-H)) (v i))) (m i) (primary i) (heq ▸ onF) h
  simp only[n,ite_eq_right h]
  by_cases d:b i=0
  ·simp[d]
  rcases mark i d with ⟨r,hr,dR⟩|⟨r,hr,dE⟩
  ·have dep:br r=b (reg r):=dR.trans (congrArg b hr).symm
   rw[←hr,←dep]
   exact und.uAWl F G (x (reg r)) (y (reg r)) z P s (br r)
    slope.le Gs onF (regForm r) (safe z hz r (Finset.mem_univ _)) (hr.symm ▸ h) (loc r)
  ·have dep:be r=b (ex r):=dE.trans (congrArg b hr).symm
   rw[←hr,←dep]
   exact u9N.uATK (x (ex r)) (y (ex r)) z P fc (decode (width q T) u)
    (er r) (be r) (L r) (exForm r) (exTests r) (heq ▸ onF) (hr.symm ▸ h)
 have dG:=uy6 w W hw.le (ubu G z) P pd
  (urK.uzR w W G Gw z)
 have extPow:=uCMt F G rho z P s extra slope.le Gs onF units qext
 letI:=Classical.decEq I
 have vanish:=uD2P x rho _ pn away extra n pow extPow (dG.trans_lt load)
 exact uxP F G 1 s slope.le Gs (by omega) z P onF vanish
theorem uBXJ {w W WF s q T H J:ℕ}
  (hw:1< w) (hs:1≤ s)
  (x:I↪K) (y:I→ K[X]) (reg:R→ I) (ex:E→ I)
  (k m b:I→ℕ) (br:R→ℕ) (be er:E→ℕ)
  (mark: ∀ i,b i≠0 →
   (∃ r:R,reg r=i∧br r=b i)∨(∃ r:E,ex r=i∧be r=b i))
  (fc:KerDIdx w WF 1→ K[X]) (F:ContactPoly (Polynomial K))
  (heq:F=∑ e,cC (fc e)*ucS e.1) (height:mixed q F≤ H)
  (irr:Irreducible F) (slope:F.natDegree=1) (inv:contactDeriv F=0)
  (quartic:(F.coeff 1).natDegree=4)
  (ord: ∀ i,twOrdGE (localized (x i) (y i) fc) (k i))
  (kreg: ∀ r,k (reg r)=2)
  (regF: ∀ r,evalXAt (F.coeff 1) (x (reg r))≠0)
  (u:Global K w W s q T) (v:Aux K m k s 1 q T H)
  (rho:K[X]) (pn:rho≠0) (away: ∀ i,rho.eval (x i)≠0) (extra:ℕ)
  (qext:umZ (rho^extra)∣resultant F (source q T u) 1 s)
  (proper:resultant F (source q T u) 1 s≠0)
  (qcap:(resultant F (source q T u) 1 s).natDegree≤ J+4*s)
  (primary: ∀ i,twOrdGE (localized (x i) (y i) (decode (width q T) u)-
    localized (x i) (y i) fc*multiplier (decode (localWidth q (T-H)) (v i))) (m i))
  (regTests: ∀ r,∀ l< br r,∀ j,2*m (reg r)+3*s≤2*l+j→j≤ J+4*s →
   ((ubo.phi F (x (reg r)) (y (reg r)) u).coeff j).coeff (2*l)=0)
  (L:E→ Fibre K)
  (exForm: ∀ r,(localized (x (ex r)) (y (ex r)) fc).coeff 0=
   (X:Fibre K)^(er r)*L r)
  (exTests: ∀ r,remainderConditions (localized (x (ex r)) (y (ex r)) fc)
   ((X:Fibre K)^(er r)) (L r) (be r) (ug8.localSource (x (ex r)) (y (ex r)) u)):
  ∃ excluded:Finset K,excluded.card≤ Fintype.card R*H ∧
   (∀ j a,(((resultant F (source q T u) 1 s).coeff j).coeff a).natDegree≤ T+s*H) ∧
   (∀ i,OrdGE (resultant F (source q T u) 1 s) (x i) (y i) (resultantOrder (m i) (k i) s)) ∧
   ∀ z∉excluded,∀ P:K[X],P.natDegree≤ w→evalContact (ubu F z) P=0 →
    IsCoprime rho (((ubu F z).coeff 1).eval P) →
    W<(∑ i,if P.eval (x i)=(y i).eval z then 2*m i else 2*b i)+extra*rho.natDegree →
    triEval (resultant F (source q T u) 1 s) z P=0:=by
 have hw0:0< w:=by omega
 have testOrder (r:R):2*m (reg r)+3*s≤ resultantOrder (m (reg r)) (k (reg r)) s:=by
  rw[kreg r]
  simp only[resultantOrder,show (2:ℕ)≠0 by decide,ite_eq_right,ite_false,show (2*2-1:ℕ)=3 from rfl,Nat.mul_comm s 3,le_refl]
 have regForm (r:R):ordinateHom (x (reg r)) (y (reg r)) (F.coeff 1)=
   monomial 4 (und.quartic F (x (reg r))):=by
  have h:=ord (reg r)
  rw[kreg r] at h
  simpa only [und.top F _ _ quartic.le] using
   u9P.form hw0 (x (reg r)) (y (reg r)) fc F heq h slope inv quartic.le
 exact uBXK hw hs x y reg ex k m b br (fun r=> m (reg r)) be er mark
  fc F heq height irr slope inv quartic ord testOrder regForm regF
  u v rho pn away extra qext proper qcap primary regTests L exForm exTests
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
theorem uAVh (D:ubN) (mid:D.gj 1=0):
  D.f1=C (D.gj 2)*X^4+C (D.gj 0):=by
 rw[D.umE,Fin.sum_univ_three]
 norm_num[mid,add_comm]
private theorem uDLq (D:ubN) (mid:D.gj 1=0) (x y:K):
  shiftBi x y D.f1=C ((D.gj 2).comp (C x+X))*X^4+
   C ((D.gj 2*(C y)^4+D.gj 0).comp (C x+X)):=by
 have t:(C (C y)+X:BiPoly K)^4=(C (C y))^4+X^4:=by
  rw[show (4:ℕ)=2*2 by decide,pow_mul,add_pow_char _ _ 2,add_pow_char _ _ 2,←pow_mul,←pow_mul]
 rw[uAVh D mid,uwC,ukZ,shiftBi_C,uoE,shiftBi_X,t,
  shiftBi_C,mul_add]
 simp only[←map_pow,←map_mul,add_comp,mul_comp,C_comp]
 rw[map_add]
 ring
theorem u2U (D:ubN) (mid:D.gj 1=0) (i:I):
  (X-C (BinaryIRSProfile.domain i))^(2*D.k i-1)∣D.gj 2*(C (D.y i))^4+D.gj 0:=by
 apply uum
 intro n hn
 have h:=(D.unm i).2 n 0 (by omega)
 change ((shiftBi (BinaryIRSProfile.domain i) (D.y i) D.f1).coeff 0).coeff n=0 at h
 rw[uDLq D mid] at h
 simpa only [coeff_add,coeff_C_mul_X_pow,if_neg (by decide:(0:ℕ)≠4),
  zero_add,coeff_C,ite_true] using h
theorem uCaR (D:ubN) (mid:D.gj 1=0)
  (load:2*(D.W_F+1-5*wY)+2097152+(D.W_F+1-wY)<
   4*((Finset.univ:Finset I).filter fun i=>2≤ D.k i).card):
  ∃ κ:K[X],hasseDeriv 2 Ndom=κ*Ndom.derivative∧op (D.gj 2) κ (Ndom*D.gj 0)=0:=by
 obtain ⟨κ,kd,rel⟩:=ucP.u7l
 refine ⟨κ,rel,?_⟩
 apply uCcp BinaryIRSProfile.domain D.y
  ((Finset.univ:Finset I).filter fun i=>2≤ D.k i) (D.gj 2) (D.gj 0) Ndom κ rel kd
 ·intro i hi
  have k:=(Finset.mem_filter.mp hi).2
  exact (pow_dvd_pow _ (by omega:3≤2*D.k i-1)).trans (u2U D mid i)
 ·intro i _
  exact ucP.ujw i
 ·have a:=D.uh3 2
  have c:=D.uh3 0
  have M:=ucP.udu
  have da:(D.gj 2).natDegree≤ D.W_F+1-5*wY:=a
  have dc:(D.gj 0).natDegree≤ D.W_F+1-wY:=c
  omega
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
private theorem uAST {R:Type*} [CommRing R] [CharP R 2] (u v:R):
  (u+v)^4=u^4+v^4:=by
 rw[show (4:ℕ)=2*2 by decide,pow_mul,add_pow_char _ _ 2,add_pow_char _ _ 2,
  ← pow_mul,← pow_mul]
theorem ur4 {R:Type*} [CommRing R] [CharP R 2] (p:R[X]):
  (p^2).derivative=0:=by
 have h2:((2:ℕ):R)=0:=CharP.cast_eq_zero R 2
 rw[derivative_pow,h2,map_zero,zero_mul,zero_mul]
theorem uAD3 {R:Type*} [CommRing R] [CharP R 2] (p:R[X]):
  (p^4).derivative=0:=by
 rw[show (4:ℕ)=2*2 by decide,pow_mul]
 exact ur4 _
private theorem uAS2 {D:ubN} (S:ubh D):
  S.p.comp (X^2)≠0:=
 fun z=> S.hp ((uhb _).mp z)
private theorem uD2I {D:ubN} (S:ubh D)
  (mid:D.gj 1=0):
  S.M21=0∧S.M10=0:=by
 have dn:S.p.comp (X^2)≠0:=uAS2 S
 obtain ⟨ab,_,bc⟩:=uuj S
 rw[mid,mul_zero,derivative_zero] at ab
 rw[mid,zero_mul,derivative_zero] at bc
 exact ⟨(uhb _).mp ((mul_eq_zero.mp ab.symm).resolve_left dn),
  (uhb _).mp ((mul_eq_zero.mp bc.symm).resolve_left dn)⟩
private theorem uD2J {D:ubN} (S:ubh D)
  (mid:D.gj 1=0):
  D.Pj 1=0∧D.Bj 1=0:=by
 have hb:D.Bj 1=0:=by
  have h:=ulj D 1
  rw[mid,derivative_zero] at h
  exact (uhb _).mp h.symm
 have hp:D.Pj 1=0:=by
  have h:=uk2 S 1
  rw[mid,zero_mul,derivative_zero] at h
  exact (uhb _).mp ((mul_eq_zero.mp h.symm).resolve_left (uAS2 S))
 exact ⟨hp,hb⟩
theorem uoi {D:ubN} (S:ubh D)
  (mid:D.gj 1=0) (y:K):
  let a:=D.gj 2
  let C₀:=D.gj 0+a*C (y^4)
  let B:=(D.A0sh y 2).comp (X^2)
  let L₀:=(D.A0sh y 0).comp (X^2)
  let W:=(a*D.gj 0).derivative
  let δ:=S.p.comp (X^2)
  let U:=S.M20.comp (X^2)
  W=δ*U ∧
  (a*C₀).derivative=W ∧
  W≠0 ∧
  C₀≠0 ∧
  a*L₀+C₀*B=(S.R+C y*δ)*U ∧
  D.ResY=a*(a*L₀+C₀*B)^4+C₀*W^4:=by
 dsimp only
 set a:=D.gj 2
 set c:=D.gj 0
 set C₀:=c+a*C (y^4)
 set B:=(D.A0sh y 2).comp (X^2)
 set L₀:=(D.A0sh y 0).comp (X^2)
 set W:=(a*c).derivative
 set δ:=S.p.comp (X^2)
 set U:=S.M20.comp (X^2)
 have dn:δ≠0:=uAS2 S
 have hW:W=δ*U:=(uuj S).2.1
 have hAC:(a*C₀).derivative=W:=by
  have h1:a*C₀=a*c+a^2*C (y^4):=by dsimp[C₀];ring
  have h2:(a^2*C (y^4)).derivative=0:=by
   rw[derivative_mul,ur4,derivative_C,zero_mul,mul_zero,add_zero]
  rw[h1,derivative_add,h2,add_zero]
 obtain ⟨hM21,hM10⟩:=uD2I S mid
 have hQ2:S.Q2=S.M20^2:=by
  unfold ubh.Q2
  rw[hM21,hM10,mul_zero,add_zero]
 have hResU:D.ResY=S.H1*U^4:=by
  rw[S.uARD,hQ2,pow_comp]
  dsimp[U]
  ring
 have hUn:U≠0:=by
  intro z
  apply D.ResY_ne_zero
  rw[hResU,z,zero_pow (by decide),mul_zero]
 have hWn:W≠0:=by
  rw[hW]
  exact mul_ne_zero dn hUn
 have hCn:C₀≠0:=by
  intro z
  apply hWn
  rw[← hAC,z,mul_zero,derivative_zero]
 obtain ⟨hP1,hB1⟩:=uD2J S mid
 have hB:B=(D.Pj 2).comp (X^2)+C y*a.derivative:=by
  dsimp[B,a]
  unfold ubN.A0sh ubN.Bsh
  simp only[Fin.val_two,add_comp,mul_comp,C_comp,← ulj D 2]
 have hCderiv:C₀.derivative=c.derivative+C (y^4)*a.derivative:=by
  dsimp[C₀]
  rw[derivative_add,derivative_mul,derivative_C,mul_zero,add_zero]
  ring
 have hL:L₀=(D.Pj 0).comp (X^2)+C (y^4)*(D.Pj 2).comp (X^2) +
   C y*C₀.derivative:=by
  dsimp[L₀]
  rw[hCderiv]
  unfold ubN.A0sh ubN.Bsh
  simp only[Fin.val_zero,hP1,hB1,mul_zero,add_zero,add_comp,mul_comp,C_comp,
   ← ulj D 0,← ulj D 2]
  dsimp[a,c]
 have hMid:a*L₀+C₀*B=(S.R+C y*δ)*U:=by
  apply mul_left_cancel₀ dn
  have hP0:δ*(D.Pj 0).comp (X^2)=c.derivative*S.R+c*S.R.derivative:=by
   have h:=uk2 S 0
   rw[derivative_mul] at h
   exact h.symm
  have hP2:δ*(D.Pj 2).comp (X^2)=a.derivative*S.R+a*S.R.derivative:=by
   have h:=uk2 S 2
   rw[derivative_mul] at h
   exact h.symm
  have hWexp:δ*U=a.derivative*C₀+a*C₀.derivative:=by
   rw[← hW,← hAC,derivative_mul]
  have hδL:δ*L₀=C₀.derivative*S.R+C₀*S.R.derivative+C y*δ*C₀.derivative:=by
   rw[hL]
   have hmul:δ*((D.Pj 0).comp (X^2)+C (y^4)*(D.Pj 2).comp (X^2) +
     C y*C₀.derivative) =
     (δ*(D.Pj 0).comp (X^2))+C (y^4)*(δ*(D.Pj 2).comp (X^2)) +
     C y*δ*C₀.derivative:=by ring
   rw[hmul,hP0,hP2,hCderiv]
   dsimp[C₀]
   ring
  have hδB:δ*B=a.derivative*S.R+a*S.R.derivative+C y*δ*a.derivative:=by
   rw[hB]
   have hmul:δ*((D.Pj 2).comp (X^2)+C y*a.derivative) =
     (δ*(D.Pj 2).comp (X^2))+C y*δ*a.derivative:=by ring
   rw[hmul,hP2]
  have hLHS:δ*(a*L₀+C₀*B)=a*(δ*L₀)+C₀*(δ*B):=by ring
  have hRHS:δ*((S.R+C y*δ)*U)=(S.R+C y*δ)*(δ*U):=by ring
  rw[hLHS,hRHS,hδL,hδB,hWexp]
  have h2:(2:K[X])=0:=CharP.cast_eq_zero _ 2
  linear_combination h2*(a*C₀*S.R.derivative)
 have hH1:S.H1=a*(S.R+C y*δ)^4+C₀*δ^4:=by
  unfold ubh.H1
  rw[mid,mul_zero,add_zero,uAST,mul_pow,← map_pow]
  dsimp[C₀,δ,a,c]
  have h2:(2:K[X])=0:=CharP.cast_eq_zero _ 2
  linear_combination -h2*(a*C (y^4)*δ^4)
 have hRes:D.ResY=a*(a*L₀+C₀*B)^4+C₀*W^4:=by
  rw[hResU,hH1,hMid,hW]
  ring
 exact ⟨hW,hAC,hWn,hCn,hMid,hRes⟩
theorem u9L {D:ubN} (S:ubh D)
  (mid:D.gj 1=0) (R T:E)
  (normal:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2) =
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4):
  ∃ (μ:K) (d r:K[X]),μ≠0∧d≠0∧r≠0 ∧
   (D.gj 2*D.gj 0).derivative*d^4=C μ*(D.gj 2)^2*Ndom^2*r^4 ∧
   ∀ y:K,∃ d₀ v:K[X],d₀≠0 ∧
    C μ*(D.gj 2*(D.gj 0+D.gj 2*C (y^4))*d₀^4) =
     (D.gj 2*D.gj 0).derivative*Ndom*d₀^4+C μ*((D.gj 2)^2*v^4):=by
 set a:=D.gj 2
 set c:=D.gj 0
 set δ:=S.p.comp (X^2)
 set M:=Ndom
 set W:=(a*c).derivative
 have hWn:W≠0:=(uoi S mid 0).2.2.1
 have dn:δ≠0:=uAS2 S
 have an:a≠0:=D.ucc
 obtain ⟨rN,rD,hrD,hR⟩:=IsFractionRing.div_surjective (A:=K[X]) R
 obtain ⟨tN,tD,htD,hT⟩:=IsFractionRing.div_surjective (A:=K[X]) T
 have hrDn:rD≠0:=nonZeroDivisors.ne_zero hrD
 have htDn:tD≠0:=nonZeroDivisors.ne_zero htD
 set d:=rD*tD
 set r':=rN*tD
 set t':=tN*rD
 have hdn:d≠0:=mul_ne_zero hrDn htDn
 have inj:Function.Injective planeMap:=IsFractionRing.injective K[X] E
 have nz (p:K[X]) (hp:p≠0):planeMap p≠0:=
  fun h=> hp (inj (h.trans (map_zero planeMap).symm))
 have hR':R=planeMap r'/planeMap d:=by
  rw[← hR]
  dsimp[r',d]
  rw[map_mul,map_mul]
  have h1:=nz rD hrDn
  have h2:=nz tD htDn
  field_simp
 have hT':T=planeMap t'/planeMap d:=by
  rw[← hT]
  dsimp[t',d]
  rw[map_mul,map_mul]
  have h1:=nz rD hrDn
  have h2:=nz tD htDn
  field_simp
 have hEval:(D.f1.map planeMap).eval (planeValue S) =
   planeMap a*(planeMap S.R/planeMap δ)^4+planeMap c:=by
  rw[(unF S).1]
  simp only[quartic,eval_add,eval_mul,eval_C,eval_pow,eval_X,mid,map_zero,zero_mul,
   add_zero]
  rfl
 rw[hEval,hR',hT'] at normal
 have hClearE:planeMap (a*c*(δ*d)^4+a^2*(S.R*d)^4) =
   planeMap (a^2*M^3*(r'*δ)^4+a^2*M^4*(t'*δ)^4):=by
  have han:=nz a an
  have hdnE:=nz d hdn
  have hδn:=nz δ dn
  simp only[map_add,map_mul,map_pow]
  field_simp at normal
  linear_combination planeMap a*normal
 have hClear:a*c*(δ*d)^4+a^2*(S.R*d)^4 =
   a^2*M^3*(r'*δ)^4+a^2*M^4*(t'*δ)^4:=
  inj hClearE
 have hDeriv:=congrArg Polynomial.derivative hClear
 have hM3:(M^3).derivative=M^2*M.derivative:=by
  rw[show M^3=M^2*M by ring,derivative_mul,ur4 M,zero_mul,zero_add]
 simp only[derivative_add,derivative_mul,uAD3,ur4,
  hM3,mul_zero,zero_mul,add_zero,zero_add] at hDeriv
 obtain ⟨hMd,hμn,_⟩:=ucP.ue4
 rw[hMd] at hDeriv
 have hWdef:W=a.derivative*c+a*c.derivative:=derivative_mul
 have hFactor:δ^4*(W*d^4)=δ^4*(C (Ndom.coeff 1)*a^2*M^2*r'^4):=by
  rw[hWdef]
  linear_combination hDeriv
 have hEq:W*d^4=C (Ndom.coeff 1)*a^2*M^2*r'^4:=
  mul_left_cancel₀ (pow_ne_zero 4 dn) hFactor
 have hr'n:r'≠0:=by
  intro z
  have h0:W*d^4=0:=by rw[hEq,z,zero_pow (by decide),mul_zero]
  exact mul_ne_zero hWn (pow_ne_zero 4 hdn) h0
 refine ⟨Ndom.coeff 1,d,r',hμn,hdn,hr'n,hEq, ?_⟩
 intro y
 refine ⟨δ*d,S.R*d+M*(t'*δ)+C y*(δ*d),mul_ne_zero dn hdn, ?_⟩
 have hh:=eq_sub_of_add_eq hClear
 rw[CharTwo.sub_eq_add] at hh
 change C (Ndom.coeff 1)*(a*(c+a*C (y^4))*(δ*d)^4) =
   W*M*(δ*d)^4+_
 rw[mul_add a c,add_mul,hh,uAST,uAST,map_pow]
 linear_combination -(M*δ^4)*hEq
theorem uD2L {D:ubN} (S:ubh D)
  (mid:D.gj 1=0) (R T:E)
  (normal:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2) =
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4):
  ∃ (μ:K) (d r:K[X]),μ≠0∧d≠0∧r≠0 ∧
   (D.gj 2*D.gj 0).derivative*d^4=C μ*(D.gj 2)^2*Ndom^2*r^4:=by
 obtain ⟨μ,d,r,hμ,hd,hr,h,_⟩:=u9L S mid R T normal
 exact ⟨μ,d,r,hμ,hd,hr,h⟩
section PolyHelpers
variable {F:Type*} [Field F]
theorem uiK (p:F[X]) (hp:p≠0) (x:F) (n:ℕ):
  (p^n).rootMultiplicity x=n*p.rootMultiplicity x:=by
 induction n with
 | zero=> simp
 | succ n ih=>
  rw[pow_succ,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero n hp) hp),ih,
   Nat.succ_mul]
theorem uBE3 (p:F[X]) (x:F) (hp':p.derivative≠0):
  p.rootMultiplicity x-1≤p.derivative.rootMultiplicity x:=by
 set k:=p.rootMultiplicity x with hk
 by_cases h0:k=0
 ·omega
 ·have hdvd:(X-C x)^k∣p:=hk ▸ pow_rootMultiplicity_dvd p x
  rcases hdvd with ⟨q,hq⟩
  have hpow:(X-C x)^k=(X-C x)^(k-1)*(X-C x):=by
   conv_lhs=> rw[← Nat.sub_add_cancel (Nat.pos_of_ne_zero h0),pow_succ]
  have hderiv:(X-C x)^(k-1)∣p.derivative:=by
   rw[hq,derivative_mul,derivative_pow]
   refine dvd_add ?_ ?_
   ·refine ⟨C (k:F)*(X-C x).derivative*q, ?_⟩
    ring
   ·rw[hpow]
    exact ⟨(X-C x)*q.derivative,by ring⟩
  exact (Polynomial.le_rootMultiplicity_iff hp').mpr hderiv
theorem uAlQ (p:F[X]) (x:F)
  (hp:p≠0) (h1:p.rootMultiplicity x=1):
  p.derivative.rootMultiplicity x=0:=by
 have hdvd:(X-C x)^1∣p:=h1 ▸ pow_rootMultiplicity_dvd p x
 rw[pow_one] at hdvd
 rcases hdvd with ⟨q,hq⟩
 have hqn:q.eval x≠0:=by
  intro hqz
  have hqdvd:X-C x∣q:=dvd_iff_isRoot.mpr hqz
  have h2:(X-C x)^2∣p:=by
   rw[hq,sq]
   exact mul_dvd_mul_left _ hqdvd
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
private theorem uDIB [CharP F 2] (p:F[X]) (x:F)
  (hp:p≠0) (hroot:p.IsRoot x) (hderiv:p.derivative.eval x≠0):
  p.rootMultiplicity x=1:=by
 have hge:1≤p.rootMultiplicity x:=(rootMultiplicity_pos hp).mpr hroot
 have hle:p.rootMultiplicity x≤1:=by
  by_contra hgt
  have h2:(X-C x)^2∣p:=
   (pow_dvd_pow _ (by omega:2≤p.rootMultiplicity x)).trans (pow_rootMultiplicity_dvd p x)
  rcases h2 with ⟨q,hq⟩
  apply hderiv
  rw[hq,derivative_mul,ur4,zero_mul,zero_add,
   eval_mul,eval_pow,eval_sub,eval_X,eval_C,sub_self,zero_pow (by decide),zero_mul]
 omega
end PolyHelpers
theorem Ndom_ne_zero:Ndom≠0:=by
 obtain ⟨hMd,hμn,_⟩:=ucP.ue4
 intro z
 have hz:Ndom.derivative=0:=by rw[z,derivative_zero]
 exact hμn (C_eq_zero.mp (hMd.symm.trans hz))
theorem uup (i:I):
  (Ndom.map ι).rootMultiplicity (ι (BinaryIRSProfile.domain i))=1:=by
 have hMn:Ndom.map ι≠0:=(Polynomial.map_ne_zero_iff ι.injective).mpr Ndom_ne_zero
 have hroot:(Ndom.map ι).IsRoot (ι (BinaryIRSProfile.domain i)):=by
  rw[IsRoot,eval_map_apply,ucP.ujw i,map_zero]
 have hderiv:(Ndom.map ι).derivative.eval (ι (BinaryIRSProfile.domain i))≠0:=by
  obtain ⟨hMd,hμn,_⟩:=ucP.ue4
  rw[derivative_map,hMd,Polynomial.map_C,eval_C]
  exact fun z=> hμn (ι.injective (z.trans (map_zero ι).symm))
 exact uDIB (Ndom.map ι) _ hMn hroot hderiv
theorem u5P (x:L)
  (away: ∀ i:I,ι (BinaryIRSProfile.domain i)≠x):
  (Ndom.map ι).rootMultiplicity x=0:=
 Polynomial.rootMultiplicity_eq_zero (ucP.u0m x away)
theorem u8D {p:K[X]} {x₀:K} {n:ℕ}
  (hdvd:(X-C (x₀^2))^n∣p):
  (X-C (ι x₀))^(2*n)∣(p.comp (X^2)).map ι:=by
 rcases hdvd with ⟨q,hq⟩
 have hcomp:p.comp (X^2)=(X-C x₀)^(2*n)*q.comp (X^2):=by
  rw[hq,mul_comp,pow_comp,sub_comp,X_comp,C_comp]
  have hsq:X^2-C (x₀^2)=(X-C x₀)^2:=by
   rw[CharTwo.sub_eq_add,CharTwo.sub_eq_add,add_pow_char _ _ 2,map_pow]
  rw[hsq,← pow_mul]
 rw[hcomp,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_sub,Polynomial.map_X,
  Polynomial.map_C]
 exact dvd_mul_right _ _
theorem uBQa (D:ubN) (mid:D.gj 1=0)
  (i:I) (hk:D.k i=3):
  (D.gj 2).eval (BinaryIRSProfile.domain i)=0:=by
 set x:=BinaryIRSProfile.domain i
 set y:=D.y i
 have hbi:=(D.unm i).2 0 4 (by omega)
 change ((shiftBi x y D.f1).coeff 4).coeff 0=0 at hbi
 have hshift:shiftBi x y D.f1 =
   C ((D.gj 2).comp (C x+X))*X^4 +
   C ((D.gj 2*(C y)^4+D.gj 0).comp (C x+X)):=by
  have t:(C (C y)+X:BiPoly K)^4=(C (C y))^4+X^4:=uAST _ _
  rw[uAVh D mid,uwC,ukZ,shiftBi_C,uoE,
   shiftBi_X,t,shiftBi_C,mul_add]
  simp only[← map_pow,← map_mul,add_comp,mul_comp,C_comp]
  rw[map_add]
  ring
 rw[hshift,coeff_add,coeff_C_mul_X_pow,ite_eq_left rfl,coeff_C,
  ite_eq_right (by decide:(4:ℕ)≠0),add_zero] at hbi
 simpa [Polynomial.coeff_zero_eq_eval_zero,eval_comp] using hbi
theorem uAnh (D:ubN) (mid:D.gj 1=0)
  (i:I) (hexc:D.f1.map (evalRingHom (BinaryIRSProfile.domain i))=0):
  (D.gj 2).eval (BinaryIRSProfile.domain i)=0:=by
 have hc:=congrArg (fun p:K[X]=> p.coeff 4) hexc
 rw[uAVh D mid] at hc
 simpa [coeff_add,coeff_C_mul_X_pow,coeff_C] using hc
private theorem uCcu {F:Type*} [Field F]
  (Res a C₀ L₀ B W:F[X]) (x:F) (ℓ b:ℕ)
  (hResNe:Res≠0) (hRes:Res=a*(a*L₀+C₀*B)^4+C₀*W^4)
  (hL:(X-C x)^ℓ∣L₀) (hB:(X-C x)^b∣B):
  min (5*a.rootMultiplicity x+4*ℓ)
   (min (a.rootMultiplicity x+4*C₀.rootMultiplicity x+4*b)
      (C₀.rootMultiplicity x+4*W.rootMultiplicity x)) ≤
   Res.rootMultiplicity x:=by
 set A₀:=a.rootMultiplicity x
 set C₀m:=C₀.rootMultiplicity x
 set m:=W.rootMultiplicity x
 have haD:(X-C x)^A₀∣a:=pow_rootMultiplicity_dvd a x
 have hCD:(X-C x)^C₀m∣C₀:=pow_rootMultiplicity_dvd C₀ x
 have hWD:(X-C x)^m∣W:=pow_rootMultiplicity_dvd W x
 have hAL:(X-C x)^(A₀+ℓ)∣a*L₀:=by rw[pow_add];exact mul_dvd_mul haD hL
 have hCB:(X-C x)^(C₀m+b)∣C₀*B:=by rw[pow_add];exact mul_dvd_mul hCD hB
 set t:=min (A₀+ℓ) (C₀m+b)
 have hSum:(X-C x)^t∣a*L₀+C₀*B:=
  dvd_add ((pow_dvd_pow _ (min_le_left _ _)).trans hAL)
   ((pow_dvd_pow _ (min_le_right _ _)).trans hCB)
 have hTerm1:(X-C x)^(A₀+4*t)∣a*(a*L₀+C₀*B)^4:=by
  rw[pow_add,mul_comm 4 t,pow_mul]
  exact mul_dvd_mul haD (pow_dvd_pow_of_dvd hSum 4)
 have hTerm2:(X-C x)^(C₀m+4*m)∣C₀*W^4:=by
  rw[pow_add,mul_comm 4 m,pow_mul]
  exact mul_dvd_mul hCD (pow_dvd_pow_of_dvd hWD 4)
 set bound:=min (5*A₀+4*ℓ) (min (A₀+4*C₀m+4*b) (C₀m+4*m))
 have hb1:bound≤A₀+4*t:=by dsimp[bound,t];omega
 have hb2:bound≤C₀m+4*m:=by dsimp[bound];omega
 have hResDvd:(X-C x)^bound∣Res:=by
  rw[hRes]
  exact dvd_add ((pow_dvd_pow _ hb1).trans hTerm1) ((pow_dvd_pow _ hb2).trans hTerm2)
 exact (Polynomial.le_rootMultiplicity_iff hResNe).mpr hResDvd
theorem uABS {D:ubN} (S:ubh D)
  (mid:D.gj 1=0) (y:K) (x:L) (ℓ b:ℕ)
  (hL:(X-C x)^ℓ∣((D.A0sh y 0).comp (X^2)).map ι)
  (hB:(X-C x)^b∣((D.A0sh y 2).comp (X^2)).map ι):
  min (5*((D.gj 2).map ι).rootMultiplicity x+4*ℓ)
   (min (((D.gj 2).map ι).rootMultiplicity x +
      4*((D.gj 0+D.gj 2*C (y^4)).map ι).rootMultiplicity x+4*b)
      (((D.gj 0+D.gj 2*C (y^4)).map ι).rootMultiplicity x +
      4*((D.gj 2*D.gj 0).derivative.map ι).rootMultiplicity x)) ≤
   (D.ResY.map ι).rootMultiplicity x:=by
 have hRes:=(uoi S mid y).2.2.2.2.2
 have hResM:D.ResY.map ι =
   ((D.gj 2).map ι) *
    (((D.gj 2).map ι)*(((D.A0sh y 0).comp (X^2)).map ι) +
     ((D.gj 0+D.gj 2*C (y^4)).map ι)*(((D.A0sh y 2).comp (X^2)).map ι))^4 +
   ((D.gj 0+D.gj 2*C (y^4)).map ι)*((D.gj 2*D.gj 0).derivative.map ι)^4:=by
  have e:=congrArg (Polynomial.map ι) hRes
  simpa only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow] using e
 exact uCcu (D.ResY.map ι) ((D.gj 2).map ι)
  ((D.gj 0+D.gj 2*C (y^4)).map ι) (((D.A0sh y 0).comp (X^2)).map ι)
  (((D.A0sh y 2).comp (X^2)).map ι) ((D.gj 2*D.gj 0).derivative.map ι) x ℓ b
  ((Polynomial.map_ne_zero_iff ι.injective).mpr D.ResY_ne_zero) hResM hL hB
theorem uApF (A₀ C₀ m:ℕ) (hm_ge:A₀+C₀-1≤m)
  (hmod:m % 4=(2*A₀) % 4) (h1:A₀+C₀=1→m=0):
  A₀≤min (5*A₀) (min (A₀+4*C₀) (C₀+4*m)):=by
 by_cases hA:A₀=0
 ·subst hA;omega
 ·by_cases hA1:A₀=1
  ·subst hA1
   by_cases hC0:C₀=0
   ·subst hC0
    have:=h1 rfl
    omega
   ·omega
  ·omega
theorem uApA (A₀ C₀ m:ℕ) (hm_ge:A₀+C₀-1≤m):
  A₀≤min (5*A₀) (min (A₀+4*C₀) (C₀+4*m))+1:=by
 omega
theorem uApB (A₀ C₀ m:ℕ) (hC:1≤C₀) (hm_ge:A₀+C₀-1≤m)
  (hmod:m % 4=(2*A₀+2) % 4) (h1:A₀+C₀=1→m=0):
  A₀+4≤min (5*A₀+8) (min (A₀+4*C₀) (C₀+4*m)):=by
 by_cases hA:A₀=0
 ·subst hA
  by_cases hC1:C₀=1
  ·subst hC1
   have:=h1 rfl
   omega
  ·omega
 ·omega
theorem uApC (A₀ C₀ m:ℕ) (hC:3≤C₀) (hm_ge:A₀+C₀-1≤m)
  (hmod:m % 4=(2*A₀+2) % 4):
  A₀+11≤min (5*A₀+16) (min (A₀+4*C₀) (C₀+4*m)):=by
 omega
theorem uApD (A₀ C₀ m:ℕ) (hA:1≤A₀) (hC:3≤C₀)
  (hm_ge:A₀+C₀-1≤m) (hmod:m % 4=(2*A₀+2) % 4):
  A₀+12≤min (5*A₀+16) (min (A₀+4*C₀) (C₀+4*m)):=by
 omega
theorem uApE (A₀ C₀ m:ℕ) (hA:1≤A₀) (hC:5≤C₀)
  (hm_ge:A₀+C₀-1≤m) (hmod:m % 4=(2*A₀+2) % 4):
  A₀+27≤min (5*A₀+24) (min (A₀+4*C₀+8) (C₀+4*m)):=by
 omega
theorem uAYB {D:ubN} (S:ubh D)
  (mid:D.gj 1=0) (cap: ∀ i,D.k i≤3)
  (R T:E)
  (normal:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2) =
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (B:Finset L) (common: ∀ x∈B,(∀ i:I,ι (BinaryIRSProfile.domain i)≠x) ∧
   ((D.gj 2).map ι).eval x=0∧((D.gj 0).map ι).eval x=0):
  2097176+16*D.n3+nativeExceptional D+4*B.card ≤
   8*(D.W_F-5242874)+12*D.n0+7*D.n1:=by
 obtain ⟨μ,d,r,hμn,hdn,hrn,hWform⟩:=uD2L S mid R T normal
 have hWn:(D.gj 2*D.gj 0).derivative≠0:=(uoi S mid 0).2.2.1
 have hmap_ne: ∀ p:K[X],p≠0→p.map ι≠0:=
  fun p hp=> (Polynomial.map_ne_zero_iff ι.injective).mpr hp
 have hW_mod: ∀ x:L,
   ((D.gj 2*D.gj 0).derivative.map ι).rootMultiplicity x % 4 =
    (2*((D.gj 2).map ι).rootMultiplicity x+2*(Ndom.map ι).rootMultiplicity x) % 4:=by
  intro x
  have hM:=congrArg (Polynomial.map ι) hWform
  simp only[Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C] at hM
  have hrm:=congrArg (fun p:L[X]=> p.rootMultiplicity x) hM
  have hLne:(D.gj 2*D.gj 0).derivative.map ι≠0:=hmap_ne _ hWn
  have hdne:(d.map ι)^4≠0:=pow_ne_zero 4 (hmap_ne d hdn)
  have hμL:ι μ≠0:=fun z=> hμn (ι.injective (z.trans (map_zero ι).symm))
  have hcne:C (ι μ)≠0:=C_ne_zero.mpr hμL
  have hane:((D.gj 2).map ι)^2≠0:=pow_ne_zero 2 (hmap_ne _ D.ucc)
  have hMne:(Ndom.map ι)^2≠0:=pow_ne_zero 2 (hmap_ne Ndom Ndom_ne_zero)
  have hrne:(r.map ι)^4≠0:=pow_ne_zero 4 (hmap_ne r hrn)
  rw[rootMultiplicity_mul (mul_ne_zero hLne hdne),
   rootMultiplicity_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero hcne hane) hMne) hrne),
   rootMultiplicity_mul (mul_ne_zero (mul_ne_zero hcne hane) hMne),
   rootMultiplicity_mul (mul_ne_zero hcne hane),
   uiK _ (hmap_ne d hdn),
   uiK _ (hmap_ne _ D.ucc),
   uiK _ (hmap_ne Ndom Ndom_ne_zero),
   uiK _ (hmap_ne r hrn),
   u08 _ hμL,zero_add] at hrm
  omega
 have hW_deriv_prop: ∀ (y:K) (x:L),
   ((D.gj 2).map ι).rootMultiplicity x +
    ((D.gj 0+D.gj 2*C (y^4)).map ι).rootMultiplicity x-1 ≤
    ((D.gj 2*D.gj 0).derivative.map ι).rootMultiplicity x ∧
   (((D.gj 2).map ι).rootMultiplicity x +
    ((D.gj 0+D.gj 2*C (y^4)).map ι).rootMultiplicity x=1 →
    ((D.gj 2*D.gj 0).derivative.map ι).rootMultiplicity x=0):=by
  intro y x
  have hAC:=(uoi S mid y).2.1
  have hCn:=(uoi S mid y).2.2.2.1
  have hPne:(D.gj 2*(D.gj 0+D.gj 2*C (y^4))).map ι≠0:=
   hmap_ne _ (mul_ne_zero D.ucc hCn)
  have hPmul:((D.gj 2*(D.gj 0+D.gj 2*C (y^4))).map ι).rootMultiplicity x =
    ((D.gj 2).map ι).rootMultiplicity x+((D.gj 0+D.gj 2*C (y^4)).map ι).rootMultiplicity x:=by
   rw[Polynomial.map_mul,
    rootMultiplicity_mul (mul_ne_zero (hmap_ne _ D.ucc) (hmap_ne _ hCn))]
  have hPd:((D.gj 2*(D.gj 0+D.gj 2*C (y^4))).map ι).derivative =
    (D.gj 2*D.gj 0).derivative.map ι:=by
   rw[derivative_map,hAC]
  refine ⟨?_, ?_⟩
  ·rw[← hPmul,← hPd]
   exact uBE3 _ x (hPd.symm ▸ hmap_ne _ hWn)
  ·intro h1
   rw[← hPd]
   exact uAlQ _ x hPne (hPmul.trans h1)
 let node:I ↪ L:=⟨fun i=> ι (BinaryIRSProfile.domain i),
  fun _ _ e=> BinaryIRSProfile.domain.injective (ι.injective e)⟩
 let orig:Finset L:=(Finset.univ:Finset I).map node
 let ext:Finset L:=((D.gj 2).map ι).roots.toFinset \ orig
 let U:Finset L:=orig ∪ ext
 have hDisj:Disjoint orig ext:=Finset.disjoint_sdiff
 have hCover:((D.gj 2).map ι).roots.toFinset ⊆ U:=by
  intro x hx
  by_cases h:x∈orig
  ·exact Finset.mem_union_left _ h
  ·exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx,h⟩)
 have sub:B ⊆ ext:=by
  intro x hx
  obtain ⟨away,ax,_⟩:=common x hx
  refine Finset.mem_sdiff.mpr ⟨Multiset.mem_toFinset.mpr
   ((mem_roots (hmap_ne _ D.ucc)).mpr ax),?_⟩
  intro hin
  obtain ⟨i,_,eq⟩:=Finset.mem_map.mp hin
  exact away i eq
 have hExt: ∀ x∈ext,((D.gj 2).map ι).rootMultiplicity x+(if x∈B then 4 else 0) ≤
   (D.ResY.map ι).rootMultiplicity x:=by
  intro x hx
  have hAway: ∀ i:I,ι (BinaryIRSProfile.domain i)≠x:=by
   intro i hi
   exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,hi⟩)
  have hmod:=hW_mod x
  rw[u5P x hAway,mul_zero,add_zero] at hmod
  obtain ⟨hm_ge,h1⟩:=hW_deriv_prop 0 x
  have hord:=uABS S mid 0 x 0 0 (by simp) (by simp)
  by_cases hb:x∈B
  ·rw[if_pos hb]
   obtain ⟨_,ax,cx⟩:=common x hb
   have apos:=(rootMultiplicity_pos (hmap_ne _ D.ucc)).mpr ax
   have cp:0<((D.gj 0+D.gj 2*C ((0:K)^4)).map ι).rootMultiplicity x:=by
    apply (rootMultiplicity_pos (hmap_ne _ (uoi S mid 0).2.2.2.1)).mpr
    simpa [Polynomial.IsRoot] using cx
   omega
  ·rw[if_neg hb,add_zero]
   exact (uApF _ _ _ hm_ge hmod h1).trans (by simpa using hord)
 let exc (i:I):Prop:=
  D.k i=2∧D.f1.map (evalRingHom (BinaryIRSProfile.domain i))=0
 let floor (i:I):ℕ:=
  if D.k i=0 then 0
  else if D.k i=1 then 4
  else if D.k i=2 then (if exc i then 12 else 11)
  else 27
 let bump (i:I):ℕ:=if D.k i=0 then 1 else 0
 have hNode: ∀ i:I,
   ((D.gj 2).map ι).rootMultiplicity (node i)+floor i ≤
    (D.ResY.map ι).rootMultiplicity (node i)+bump i:=by
  intro i
  have hmod:=hW_mod (node i)
  change ((D.gj 2*D.gj 0).derivative.map ι).rootMultiplicity (node i) % 4 =
    (2*((D.gj 2).map ι).rootMultiplicity (node i) +
     2*(Ndom.map ι).rootMultiplicity (ι (BinaryIRSProfile.domain i))) % 4 at hmod
  rw[uup i,mul_one] at hmod
  obtain ⟨hm_ge,h1⟩:=hW_deriv_prop (D.y i) (node i)
  have hnode:node i=ι (BinaryIRSProfile.domain i):=rfl
  have hL:(X-C (node i))^(2*D.k i)∣((D.A0sh (D.y i) 0).comp (X^2)).map ι:=by
   rw[hnode]
   simpa only [Fin.val_zero,Nat.sub_zero] using
    u8D (D.upQ i 0).1
  have hB:(X-C (node i))^(2*(D.k i-2))∣((D.A0sh (D.y i) 2).comp (X^2)).map ι:=
   u8D (D.upQ i 2).1
  have hord:=uABS S mid (D.y i) (node i) (2*D.k i) (2*(D.k i-2)) hL hB
  have hC_dvd:(X-C (node i))^(2*D.k i-1)∣(D.gj 0+D.gj 2*C ((D.y i)^4)).map ι:=by
   have hrec:=u2U D mid i
   have heq:D.gj 2*C (D.y i)^4+D.gj 0=D.gj 0+D.gj 2*C ((D.y i)^4):=by
    rw[← map_pow];ring
   rw[heq] at hrec
   have hm:=_root_.map_dvd (Polynomial.mapRingHom ι) hrec
   rw[hnode]
   simpa only [Polynomial.coe_mapRingHom,Polynomial.map_pow,
    Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C] using hm
  have hCne:(D.gj 0+D.gj 2*C ((D.y i)^4)).map ι≠0:=
   hmap_ne _ (uoi S mid (D.y i)).2.2.2.1
  have hCge:2*D.k i-1≤((D.gj 0+D.gj 2*C ((D.y i)^4)).map ι).rootMultiplicity (node i):=
   (Polynomial.le_rootMultiplicity_iff hCne).mpr hC_dvd
  have hcap:=cap i
  have hcases:D.k i=0∨D.k i=1∨D.k i=2∨D.k i=3:=by omega
  rcases hcases with hk | hk | hk | hk
  ·simp only[floor,bump,hk, ↓reduceIte,add_zero]
   have ha:=uApA _ _ _ hm_ge
   rw[hk] at hord
   omega
  ·simp only[floor,bump,hk,show (1:ℕ)≠0 by decide, ↓reduceIte,add_zero]
   rw[hk] at hord hCge
   have ha:=uApB _ _ _ (by omega) hm_ge hmod h1
   omega
  ·simp only[floor,bump,hk,show (2:ℕ)≠0 by decide,show (2:ℕ)≠1 by decide,
    ↓reduceIte,add_zero]
   rw[hk] at hord hCge
   by_cases he:exc i
   ·simp only[he, ↓reduceIte]
    have hAz:((D.gj 2).map ι).IsRoot (node i):=by
     rw[IsRoot,hnode,eval_map_apply,uAnh D mid i he.2,map_zero]
    have hAge:1≤((D.gj 2).map ι).rootMultiplicity (node i):=
     (rootMultiplicity_pos (hmap_ne _ D.ucc)).mpr hAz
    have ha:=uApD _ _ _ hAge (by omega) hm_ge hmod
    omega
   ·simp only[he, ↓reduceIte]
    have ha:=uApC _ _ _ (by omega) hm_ge hmod
    omega
  ·simp only[floor,bump,hk,show (3:ℕ)≠0 by decide,show (3:ℕ)≠1 by decide,
    show (3:ℕ)≠2 by decide, ↓reduceIte,add_zero]
   rw[hk] at hord hCge
   have hAz:((D.gj 2).map ι).IsRoot (node i):=by
    rw[IsRoot,hnode,eval_map_apply,uBQa D mid i hk,map_zero]
   have hAge:1≤((D.gj 2).map ι).rootMultiplicity (node i):=
    (rootMultiplicity_pos (hmap_ne _ D.ucc)).mpr hAz
   have ha:=uApE _ _ _ hAge (by omega) hm_ge hmod
   omega
 have hOrigSum:
   (∑ x∈orig,((D.gj 2).map ι).rootMultiplicity x)+(∑ i:I,floor i) ≤
    (∑ x∈orig,(D.ResY.map ι).rootMultiplicity x)+(∑ i:I,bump i):=by
  simp only[orig,Finset.sum_map,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun i _=> hNode i)
 have hExtSum:=Finset.sum_le_sum hExt
 rw[Finset.sum_add_distrib,← Finset.sum_filter,
   show ext.filter (fun x=> x∈B)=B from
    Finset.ext (fun x=> by simp only[Finset.mem_filter];exact ⟨And.right,fun h=> ⟨sub h,h⟩⟩),
   Finset.sum_const,smul_eq_mul] at hExtSum
 have hUSum:
   (∑ x∈U,((D.gj 2).map ι).rootMultiplicity x)+(∑ i:I,floor i)+4*B.card ≤
    (∑ x∈U,(D.ResY.map ι).rootMultiplicity x)+(∑ i:I,bump i):=by
  rw[Finset.sum_union hDisj,Finset.sum_union hDisj]
  omega
 have hAdeg:(∑ x∈U,((D.gj 2).map ι).rootMultiplicity x)=(D.gj 2).natDegree:=by
  rw[ujo _ _ hCover,natDegree_map_eq_of_injective ι.injective]
 have hRdeg:(∑ x∈U,(D.ResY.map ι).rootMultiplicity x)≤D.ResY.natDegree:=by
  have h:=uj9 (D.ResY.map ι) U
  rwa [natDegree_map_eq_of_injective ι.injective] at h
 have hResCol:=D.uAGZ
 have hBump:(∑ i:I,bump i)=D.n0:=by
  unfold bump ubN.n0
  rw[Finset.sum_ite,Finset.sum_const_zero,add_zero,Finset.sum_const,smul_eq_mul,mul_one]
 have hFloor:(∑ i:I,floor i) =
   4*D.n1+11*D.n2+nativeExceptional D+27*D.n3:=by
  have hpt: ∀ i∈(Finset.univ:Finset I),floor i =
    (if D.k i=1 then 4 else 0)+(if D.k i=2 then 11 else 0) +
    (if exc i then 1 else 0)+(if 3≤D.k i then 27 else 0):=by
   intro i _
   have hcap:=cap i
   dsimp only[floor,exc]
   by_cases h0:D.k i=0
   ·simp[h0]
   ·by_cases h1:D.k i=1
    ·simp[h1]
    ·by_cases h2:D.k i=2
     ·by_cases hf:D.f1.map (evalRingHom (BinaryIRSProfile.domain i))=0
      ·simp[h2,hf]
      ·simp[h2,hf]
     ·have h3:D.k i=3:=by omega
      simp[h3]
  rw[Finset.sum_congr rfl hpt]
  simp only[Finset.sum_add_distrib,Finset.sum_ite,Finset.sum_const_zero,add_zero,
   Finset.sum_const,smul_eq_mul,mul_one]
  unfold ubN.n1 ubN.n2 ubN.n3 nativeExceptional
  dsimp only[exc]
  ring
 have hNsum:=D.n_sum_eq_N
 have hWlo:=D.hWF_lo
 change D.n0+D.n1+D.n2+D.n3=2097152 at hNsum
 change 5*1048575≤D.W_F+1 at hWlo
 change D.ResY.natDegree≤8*D.W_F-20*1048575+4+(D.gj 2).natDegree at hResCol
 rw[hAdeg,hBump,hFloor] at hUSum
 omega
theorem uD2K {D:ubN} (S:ubh D)
  (mid:D.gj 1=0) (cap: ∀ i,D.k i≤3)
  (R T:E)
  (normal:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2) =
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4):
  2097176+16*D.n3+nativeExceptional D ≤
   8*(D.W_F-5242874)+12*D.n0+7*D.n1:=by
 simpa using uAYB S mid cap R T normal ∅ (by simp)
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
private theorem uBiH {J:Type*} [Fintype J] [DecidableEq J]
  (base extra boost A W:ℕ) (pos:0< base) (ap:0< A)
  (R T Az:Finset J) (m b:J→ℕ)
  (hm: ∀ i,m i=base+(if i∈R then extra else 0)+(if i∈T then boost else 0))
  (hb: ∀ i,b i=if i∈R then extra else 0)
  (Wcap:W≤2*(base*A+extra*R.card+boost*T.card)-1)
  (many:A≤ Az.card) (forced:T⊆Az):
  W<∑ i,if i∈Az then 2*m i else 2*b i:=by
 have h (i:J):(if i∈Az then 2*m i else 2*b i) =
   ((if i∈Az then 2*base else 0)+(if i∈R then 2*extra else 0)+
    (if i∈T then 2*boost else 0)):=by
  by_cases fit:i∈Az
  ·simp only[ite_eq_left fit,hm]
   split_ifs<;>ring
  ·have absent:i∉T:=fun h=> fit (forced h)
   simp only[ite_eq_right fit,ite_eq_right absent,hb,add_zero,zero_add]
   split_ifs<;>rfl
 simp only[h,Finset.sum_add_distrib,←Finset.sum_filter,Finset.filter_mem_eq_inter,
  Finset.univ_inter,Finset.sum_const,nsmul_eq_mul,Nat.cast_id]
 calc
  W≤2*(base*A+extra*R.card+boost*T.card)-1:=Wcap
  _<2*(base*A+extra*R.card+boost*T.card):=by
   apply Nat.sub_lt _ (by decide)
   positivity
  _≤2*(base*Az.card+extra*R.card+boost*T.card):=
   Nat.mul_le_mul_left 2
    (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left base many) _) _)
  _=_:=by ring
theorem uxF {w W WF s q T H J:ℕ} (hw:1< w) (hs:1≤ s) (hH:H≤ T)
  (x:I↪K) (y:I→ K[X]) (hy: ∀ i,(y i).natDegree≤ q)
  (k m b:I→ℕ) (reg:R→ I) (br:R→ℕ)
  (marks: ∀ i,b i≠0 → ∃ r,reg r=i∧br r=b i)
  (R₀ T₀:Finset I) (base extra boost A:ℕ) (pos:0< base) (ap:0< A)
  (cover: ∀ i∈R₀,∃ r,reg r=i∧br r=extra)
  (hm: ∀ i,m i=base+(if i∈R₀ then extra else 0)+(if i∈T₀ then boost else 0))
  (hb: ∀ i,b i=if i∈R₀ then extra else 0)
  (Wcap:W≤2*(base*A+extra*R₀.card+boost*T₀.card)-1)
  (fc:KerDIdx w WF 1→ K[X]) (F:ContactPoly (Polynomial K))
  (heq:F=∑ e,cC (fc e)*ucS e.1) (height:mixed q F≤ H)
  (hirr:Irreducible F) (slope:F.natDegree=1) (inv:contactDeriv F=0)
  (fweight:wdeg w F≤ WF) (hwf:w-1≤ WF)
  (hirrK:Irreducible (liftCRat F)) (total:totalDegree F=5)
  (quartic:(F.coeff 1).natDegree=4) (fdeg: ∀ j,(F.coeff j).natDegree≤5)
  (ord: ∀ i,twOrdGE (localized (x i) (y i) fc) (k i))
  (exactOrd: ∀ i,∃ a b,a+b=k i∧twCoeff (localized (x i) (y i) fc) a b≠0)
  (kreg: ∀ r,k (reg r)=2) (regF: ∀ r,evalXAt (F.coeff 1) (x (reg r))≠0)
  (surplus:(∑ i,Fintype.card (Seeds (m i) s q T))+
    (∑ r,Fintype.card (ubo.Tests (m (reg r)) s (br r) J (T+s*H)))+
    Fintype.card (TotalSlots w (W-wdeg w F) (s-1) q (T-mixed q F) (J-5)) <
   Fintype.card (TotalSlots w W s q T J)+
    (∑ i,Fintype.card (Seeds (m i-k i) (s-1) q (T-H)))):
  ∃ (Q:BiPoly (Polynomial K)) (E:Finset K),Q≠0∧Q.natDegree≤ J+4*s ∧
   E.card≤ Fintype.card R*H∧(∀ j a,((Q.coeff j).coeff a).natDegree≤ T+s*H) ∧
   ucT.Weighted.ubm Q w+2*extra*R₀.card≤ W+s*(WF-(w-1)) ∧
   (∀ i,resultantOrder (m i) (k i) s≤ lineOrd Q (x i) (y i)+(if i∈R₀ then 2*extra else 0)) ∧
   ∀ z∉E,∀ (P:K[X]) (Az:Finset I),P.natDegree≤ w→evalContact (ubu F z) P=0 →
    (∀ i,i∈Az↔P.eval (x i)=(y i).eval z) →
    A≤ Az.card→T₀⊆Az →
    triEval Q z P=0:=by
 let JB:=W/(w-1)
 have exRows:Fintype.card (ExceptionalRows Empty s JB T H Empty.elim)=0:=by
  simp only[ExceptionalRows,Fintype.card_sigma,Fintype.sum_empty]
 have exCols:Fintype.card (ExceptionalColumns Empty s JB T H Empty.elim Empty.elim)=0:=by
  simp only[ExceptionalColumns,Fintype.card_sigma,Fintype.sum_empty]
 have hae:
   (∑ i,Fintype.card (Seeds (m i) s q T))+
    (∑ r,Fintype.card (ubo.Tests (m (reg r)) s (br r) J (T+s*H)))+
    Fintype.card (ExceptionalRows Empty s JB T H Empty.elim)+
    Fintype.card (TotalSlots w (W-wdeg w F) (s-1) q (T-mixed q F) (J-5)) <
   Fintype.card (TotalSlots w W s q T J)+
    (∑ i,Fintype.card (Seeds (m i-k i) (s-1) q (T-H)))+
    Fintype.card (ExceptionalColumns Empty s JB T H Empty.elim Empty.elim):=by
  rw[exRows,exCols,add_zero,add_zero]
  exact surplus
 obtain ⟨u,v,n,td,pr,re,_⟩:=interpolate hw hs hH (le_refl JB) x y hy k m reg
  (Empty.elim:Empty→ I) br Empty.elim fc F heq height hirr slope inv hirrK total fdeg ord exactOrd
  Empty.elim Empty.elim Empty.elim (fun x=> x.elim) (fun x=> x.elim)
  (fun x=> x.elim) (fun x=> x.elim) hae
 have deg:=uq4 F (source q T u) s J (fdeg 0) quartic.le td
 obtain ⟨Q',E,qn,qd,ec,zd,wt,ordQ,cap⟩:=urR hw hs x y reg (Empty.elim:Empty→ I)
  R₀ extra k m b br Empty.elim Empty.elim cover (fun i hi=> Or.inl (marks i hi))
  fc F heq height hirr slope inv fweight hwf quartic ord kreg regF
  u v n deg pr re Empty.elim (fun x=> x.elim) (fun x=> x.elim)
 refine ⟨Q',E,qn,qd,ec,zd,wt,ordQ,?_⟩
 intro z hz P Az pd root fit many forced
 have load:=uBiH base extra boost A W pos ap R₀ T₀ Az m b hm hb Wcap many forced
 exact cap z hz P Az pd root fit load
end ProximityPrize.SubmissionBinaryLower.udj
section
/-!
# 64.44 quartic gates
The first certificate gives a coarse bound on t and p. The second uses
a regular-site miss budget for the middle range. The derivative includes a separate credit for triple sites.
The last certificate restricts t+2p to 496600.
The short-window certificate keeps the double cost of zero-order sites.
Adapted from the public 64.36 proof.
-/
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
/-! ### P64 allowance check at 64.44 (`A = 1478101`) -/
def A6430:ℕ:=1476580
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
private theorem uCHd:
  affineMoments 1048575 1154 13016 1155 =
   ![667590,513599240,0,538547066283380,466247122634836235,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uCHf:
  affineMoments 1048575 1154 13016 13015 =
   ![14359960,97517197470,0,102254087183229750,889363091404757118765,0,0,0]:=by
 apply udB 1048575 1154 13016 1155 5930 0 1154 0 1155 0 0 (by decide) _ _ uCHd
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uCHe:
  affineMoments 1048575 1154 13016 13016 =
   ![14361114,97532216780,0,102269836055547719,889568062977975485300,0,0,0]:=by
 rw[show (13016:ℕ)=13015+1 by decide,momentsNext,uCHf]
 decide +kernel
private theorem uCHg:
  moments 1048575 1154 13016 =
   (14361114,97532216780,102269836055547719,889568062977975485300):=by
 rw[uj1,uCHe];rfl
private theorem uCHY:
  affineMoments 1048575 1153 13011 1154 =
   ![666435,512266370,0,537149452789565,464634276662973725,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uCHa:
  affineMoments 1048575 1153 13011 13010 =
   ![14342331,97358126858,0,102087289733257613,887569206772805808845,0,0,0]:=by
 apply udB 1048575 1153 13011 1154 5928 0 1153 0 1154 0 0 (by decide) _ _ uCHY
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uCHZ:
  affineMoments 1048575 1153 13011 13011 =
   ![14343484,97373127388,0,102103018913338235,887773843405654701065,0,0,0]:=by
 rw[show (13011:ℕ)=13010+1 by decide,momentsNext,uCHa]
 decide +kernel
private theorem uCHb:
  moments 1048575 1153 13011 =
   (14343484,97373127388,102103018913338235,887773843405654701065):=by
 rw[uj1,uCHZ];rfl
private theorem uAv9:
  rankKerD 4623 1154=21854664364∧localMoment 4623 1154=76122490599917:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uAv8:
  rankKerD 4623 1153=21837957273∧localMoment 4623 1153=76056360898575:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uAv7:
  rankKerD 4622 1153=21827957293∧localMoment 4622 1153=76007065396952:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uAv6:
  rankKerD 4621 1153=21817959620∧localMoment 4621 1153=75957791221237:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uAv5:
  rankKerD 5919 1154=36765738580∧localMoment 5919 1154=159683149491965:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uAv4:
  rankKerD 5916 1153=36697900710∧localMoment 5916 1153=159302287504992:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
attribute [local irreducible] rankKerD localMoment
def uATg (n₃:ℕ):ℕ:=2*(4623*A6430+1296*n₃)-1
noncomputable def uqH {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 4623+if i∈three f then 1296 else 0
def utg (q T H m k:ℕ):ℤ:=
 (rankKerD m 1154:ℤ)*(T+1)-q*localMoment m 1154 -
  ((rankKerD (m-k) 1153:ℤ)*((T:ℤ)-H+1)-q*localMoment (m-k) 1153)
def uAFK (q T H:ℕ) (n₀ n₁ n₃:ℤ):ℤ:=
 let c:=utg q T H 4623 2
 2097152*c+n₀*(utg q T H 4623 0-c) +
  n₁*(utg q T H 4623 1-c)+n₃*(utg q T H 5919 3-c)
def uuY (q:ℕ) (W WF:ℤ) (H:ℕ) (n₀ n₁ n₃:ℤ):ℤ:=
 let T:=1658830128*q
 ((W+1)*(((T:ℤ)+1)*14361114-q*97532216780) -
  (((T:ℤ)+1)*102269836055547719-q*889568062977975485300)) -
 ((W-WF+2)*(((T:ℤ)-H+1)*14343484-q*97373127388) -
  (((T:ℤ)-H+1)*102103018913338235-q*887773843405654701065)) -
 2*uAFK q T H n₀ n₁ n₃
def u4Z (q:ℕ) (upper:Bool) (t n₀ n₁ n₃:ℤ):ℤ:=
 if q=1 then
  if upper=false then
   -8085476954195996640241+23793306040902048*t+66345221472019798*n₀+33168783836228204*n₁ -27485620820286146*n₃
  else
   -8085387307407174467575+23793305438475720*t+66345219792216946*n₀+33168782996423672*n₁ -27485309246295530*n₃
 else
  if upper=false then
   -16170953903517908010754+47586612067460612*t+132690442904044290*n₀+66337567652461062*n₁ -54971241624003000*n₃
  else
   -16170774609940263665422+47586610862607956*t+132690439544438586*n₀+66337565972851998*n₁ -54970618476021768*n₃
theorem uAwB (q:ℕ) (hq:q=1∨q=2) (upper:Bool)
  (t n₀ n₁ n₃:ℤ):
  uuY q (9246*A6430-1+2592*n₃) (t+5242874)
   ((if upper then 42 else 0)*q) n₀ n₁ n₃ =
  u4Z q upper t n₀ n₁ n₃:=by
 rcases hq with rfl | rfl<;>cases upper <;>
  norm_num[uuY,u4Z,uAFK,utg,A6430,
   uAv9.1,uAv9.2,uAv8.1,uAv8.2,
   uAv7.1,uAv7.2,uAv6.1,uAv6.2,
   uAv5.1,uAv5.2,uAv4.1,uAv4.2] <;>
  ring
private theorem uCH1 (q:ℕ) (W WF:ℤ) (H:ℕ) (n₀ n₁ n₃:ℤ)
  (hp:0<q) (hi:H≤42*q)
  (p0:0<uuY q W WF 0 n₀ n₁ n₃)
  (p1:0<uuY q W WF (42*q) n₀ n₁ n₃):
  0<uuY q W WF H n₀ n₁ n₃:=by
 have eq:(42*(q:ℤ))*uuY q W WF H n₀ n₁ n₃ =
   ((42*(q:ℤ))-H)*uuY q W WF 0 n₀ n₁ n₃ +
   (H:ℤ)*uuY q W WF (42*q) n₀ n₁ n₃:=by
  unfold uuY uAFK utg
  push_cast;ring
 by_contra! hle
 have hL:42*(q:ℤ)*uuY q W WF H n₀ n₁ n₃≤0:=
  mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
 have h1:0≤(H:ℤ):=Int.natCast_nonneg H
 have h2:0≤42*(q:ℤ)-H:=by omega
 rcases (show 0<(H:ℤ)∨0<42*(q:ℤ)-H by omega) with a | a
 ·have:=mul_pos a p1;have:=mul_nonneg h2 p0.le;omega
 ·have:=mul_pos a p0;have:=mul_nonneg h1 p1.le;omega
def uAYr (q:ℕ) (t n₀ n₁ n₃:ℤ):Prop:=
 0<u4Z q false t n₀ n₁ n₃ ∧
 0<u4Z q true t n₀ n₁ n₃
theorem uCH2 (q:ℕ) (hq:q=1∨q=2)
  (t n₀ n₁ n₃:ℕ) (hv:n₃≤97615) (vn:n₃≤t)
  (hfail: ¬uAYr q t n₀ n₁ n₃):
  t+5242874≤5695538∧n₀+n₁≤243774+2*n₃:=by
 have hbase:1000*t+1394*(n₀+n₁)≤339822000+1156*n₃:=by
  unfold uAYr at hfail
  push Not at hfail
  by_cases h0:0<u4Z q false t n₀ n₁ n₃
  ·have h1:=hfail h0
   rcases hq with rfl | rfl<;>unfold u4Z at h1<;>omega
  ·have h1:u4Z q false t n₀ n₁ n₃≤0:=le_of_not_gt h0
   rcases hq with rfl | rfl<;>unfold u4Z at h1<;>omega
 omega
def uAn6 (u₀ u₁:I→K) (q:ℕ) (S:Finset K) (P:K→K[X]) (Az:K→Finset I):Prop:=
 ∃ Q:BiPoly (Polynomial K),Q≠0∧Q.natDegree≤17633 ∧
  (∀ j a,((Q.coeff j).coeff a).natDegree≤1658878596*q) ∧
  ubm Q wY≤19471733443 ∧
  (∀ z∈S,BCHKSSubstitutionVanish.triEval Q z (P z)=0) ∧
  (∀ z∈S,(ubm Q wY:ℤ) -
   (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(4623:ℤ)*((Az z).card-(A6430:ℤ))≤109630000)
private theorem uCHz {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q)
  (T H:ℕ) (kcap: ∀ i,f.k i≤3):
  (∑ i:I,utg q T H (uqH f i) (f.k i)) =
   uAFK q T H (count f.k 0) (count f.k 1) (count f.k 3):=by
 let c:=utg q T H 4623 2
 have term (i:I):
   utg q T H (uqH f i) (f.k i) =
   c+(if f.k i=0 then utg q T H 4623 0-c else 0) +
    (if f.k i=1 then utg q T H 4623 1-c else 0) +
    (if f.k i=3 then utg q T H 5919 3-c else 0):=by
  have hk:=kcap i
  interval_cases h:f.k i<;>simp[uqH,three,h,c]
 simp only[term,Finset.sum_add_distrib,← Finset.sum_filter,
  Finset.sum_const,nsmul_eq_mul,Finset.card_univ,
  BinaryLargeGap.index_card,count,uAFK,c]
 rfl
private theorem uCH4 (W q T:ℕ) (h:1048575*13015≤W) (r:q*13015≤T+1):
  (linearDimension 1048575 W 1154 q T 13015 1:ℤ) =
   ((W:ℤ)+1)*(((T:ℤ)+1)*14361114-q*97532216780) -
    (((T:ℤ)+1)*102269836055547719-q*889568062977975485300):=by
 have ss:=ulF 1048575 W 1154 q T 13015 1 (by decide) (by decide) h r
 dsimp only at ss
 rw[uCHg] at ss
 dsimp only at ss
 zify at ss
 linear_combination ss
private theorem uCHy (W WF q T H:ℕ) (hW:WF≤W) (hT:H≤T)
  (h:1048575*13010≤W-WF) (r:q*13010≤T-H+1):
  (linearDimension 1048575 (W-WF) 1153 q (T-H) 13010 2:ℤ) =
   ((W:ℤ)-WF+2)*(((T:ℤ)-H+1)*14343484-q*97373127388) -
    (((T:ℤ)-H+1)*102103018913338235-q*887773843405654701065):=by
 have cs:=ulF 1048575 (W-WF) 1153 q (T-H) 13010 2 (by decide) (by decide) h r
 dsimp only at cs
 rw[uCHb] at cs
 dsimp only at cs
 zify [hW,hT] at cs
 linear_combination cs
private theorem uCH3 (wf n₃:ℕ) (hwf:wf≤5872020):
  1048575*13015≤2*(4623*1476580+1296*n₃)-1 ∧
  1048575*13010≤2*(4623*1476580+1296*n₃)-1-wf ∧
  wf≤2*(4623*1476580+1296*n₃)-1:=by
 omega
theorem uCH0 {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874≤f.WF) (wfHi:f.WF≤5872020)
  (height:mixed q f.F≤42*q) (kcap: ∀ i,f.k i≤3)
  (vCap:(three f).card≤97615) (vn:count f.k 3≤f.WF-5242874)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (deg: ∀ z∈S,(P z).natDegree≤wY)
  (van: ∀ z∈S,evalContact (ubu f.F z) (P z)=0)
  (many: ∀ z∈S,A6430≤(Az z).card)
  (agree: ∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
  (forced: ∀ z∈S,three f ⊆ Az z)
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)≤95000):
  uAn6 u₀ u₁ q S P Az ∨
   (f.WF≤5695538∧count f.k 0+count f.k 1≤243774+2*count f.k 3):=by
 have h3eq:(three f).card=count f.k 3:=rfl
 by_cases hpass:uAYr q (f.WF-5242874:ℕ) (count f.k 0) (count f.k 1) (count f.k 3)
 ·left
  let H:=mixed q f.F
  let T:=1658830128*q
  let W:=uATg (three f).card
  have hWint:(W:ℤ)=9246*A6430-1+2592*((count f.k 3:ℕ):ℤ):=by
   dsimp only[W,uATg,A6430]
   rw[h3eq]
   omega
  have hWFint:((f.WF-5242874:ℕ):ℤ)+5242874=(f.WF:ℤ):=by omega
  have hp0:0<uuY q W f.WF 0 (count f.k 0) (count f.k 1) (count f.k 3):=by
   have he:=uAwB q hq false (f.WF-5242874:ℕ) (count f.k 0) (count f.k 1) (count f.k 3)
   rw[ite_eq_right Bool.false_ne_true,zero_mul,← hWint,hWFint] at he
   exact he.symm ▸ hpass.1
  have hp1:0<uuY q W f.WF (42*q) (count f.k 0) (count f.k 1) (count f.k 3):=by
   have he:=uAwB q hq true (f.WF-5242874:ℕ) (count f.k 0) (count f.k 1) (count f.k 3)
   rw[ite_eq_left rfl,← hWint,hWFint] at he
   exact he.symm ▸ hpass.2
  have hpos:0<uuY q W f.WF H (count f.k 0) (count f.k 1) (count f.k 3):=
   uCH1 q W f.WF H (count f.k 0) (count f.k 1) (count f.k 3)
    (by rcases hq with rfl | rfl<;>decide) height hp0 hp1
  have hT:H≤T:=height.trans (Nat.mul_le_mul_right q (by decide))
  obtain ⟨hsr,hcr,hWle⟩:=uCH3 f.WF (three f).card wfHi
  have hrt:q*13015≤T+1:=by rcases hq with rfl | rfl<;>decide
  have hrc:q*13010≤T-H+1:=by rcases hq with rfl | rfl<;>omega
  have hloc (i:I):
    utg q T H (uqH f i) (f.k i) =
     (Fintype.card (Seeds (uqH f i) 1154 q T):ℤ) -
      Fintype.card (Seeds (uqH f i-f.k i) 1153 q (T-H)):=by
   have hd:uqH f i≤5919:=by unfold uqH;split_ifs<;>omega
   have hr1:q*(1154+2*uqH f i)≤T+1:=by rcases hq with rfl | rfl<;>omega
   have hr2:q*(1153+2*(uqH f i-f.k i))≤T-H+1:=by
    have:=Nat.sub_le (uqH f i) (f.k i)
    rcases hq with rfl | rfl<;>omega
   have a:=udb (uqH f i) 1154 q T hr1
   have b:=udb (uqH f i-f.k i) 1153 q (T-H) hr2
   unfold utg
   zify [hT] at a b
   linarith only[a,b]
  have hlow:=(uki wY W 1154 q T 13015 (by decide) hsr).1
  have hhigh:=(uki wY (W-f.WF) 1153 q (T-H) 13010 (by decide) hcr).2
  have hse:=uCH4 W q T hsr hrt
  have hce:=uCHy W f.WF q T H hWle hT hcr hrc
  have hsurp:
    (∑ i,Fintype.card (Seeds (uqH f i) 1154 q T)) +
     Fintype.card (TotalSlots wY (W-wdeg wY f.F) 1153 q (T-H) 13010) <
    Fintype.card (TotalSlots wY W 1154 q T 13015) +
     ∑ i,Fintype.card (Seeds (uqH f i-f.k i) 1153 q (T-H)):=by
   rw[f.fw]
   have hlin:(linearDimension wY (W-f.WF) 1153 q (T-H) 13010 2:ℤ) +
     2*(∑ i,utg q T H (uqH f i) (f.k i)) <
     (linearDimension wY W 1154 q T 13015 1:ℤ):=by
    rw[uCHz f T H kcap]
    change (linearDimension 1048575 (W-f.WF) 1153 q (T-H) 13010 2:ℤ)+_ <
     (linearDimension 1048575 W 1154 q T 13015 1:ℤ)
    rw[hse,hce]
    unfold uuY at hpos
    dsimp only[T,H,W] at hpos ⊢
    linarith only[hpos]
   simp only[hloc,Finset.sum_sub_distrib,← Nat.cast_sum] at hlin
   omega
  obtain ⟨Q,E,qn,qd,exc,zcap,wt,ord,roots⟩:=uxF
   (R:=Fin 0) (w:=wY) (W:=W) (WF:=f.WF) (s:=1154) (q:=q) (T:=T) (H:=H) (J:=13015)
   (by decide) (by decide) hT BinaryIRSProfile.domain (linePow u₀ u₁ q)
   (ubx.ugF u₀ u₁ q) f.k (uqH f) (fun _=> 0)
   Fin.elim0 (fun _=> 0) (fun _ h=> (h rfl).elim) ∅ (three f) 4623 0 1296 A6430
   (by decide) (by decide) (fun _ h=> (Finset.notMem_empty _ h).elim)
   (fun i=> by simp[uqH]) (fun i=> by simp) (by simp[W,uATg])
   f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.fw.le f.lower f.lifted
   (urD f.F f.slope (f.degree 0) f.quartic) f.quartic f.degree f.ord f.exactOrd
   (fun r=> r.elim0) (fun r=> r.elim0)
   (by simpa only [Finset.univ_eq_empty,Finset.sum_empty,add_zero] using hsurp)
  simp only[Fintype.card_fin,zero_mul] at exc
  have hemp:E = ∅ :=Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero exc)
  have hwt:ubm Q wY≤W+1154*(f.WF-(wY-1)):=by simpa using wt
  have hWmax:ubm Q wY≤19471733443:=by
   have:W+1154*(f.WF-(wY-1))≤19471733443:=by
    dsimp only[W,uATg,A6430]
    change 2*(4623*1476580+1296*(three f).card)-1+1154*(f.WF-1048574)≤_
    omega
   exact hwt.trans this
  have hSeed: ∀ j a,((Q.coeff j).coeff a).natDegree≤1658878596*q:=by
   intro j a
   have:=zcap j a
   have:T+1154*H≤1658878596*q:=by dsimp only[T,H];omega
   exact (zcap j a).trans this
  have hRoot: ∀ z∈S,BCHKSSubstitutionVanish.triEval Q z (P z)=0:=fun z hz=>
   roots z (by simp[hemp]) (P z) (Az z) (deg z hz) (van z hz)
    (fun i=> by rw[udz];exact agree z hz i) (many z hz) (forced z hz)
  have hDef: ∀ z∈S,(ubm Q wY:ℤ) -
    (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
    2*(4623:ℤ)*((Az z).card-(A6430:ℤ))≤109630000:=by
   intro z hz
   have hsite (i:I):
     (9246:ℤ)+(if i∈three f then (2592:ℤ) else 0) +
      (1154:ℤ)*ucU.charge (f.k i) ≤
      lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):=by
    have o:resultantOrder (uqH f i) (f.k i) 1154 ≤
      lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):=by
     simpa using ord i
    have hk:=kcap i
    unfold resultantOrder uqH at o
    unfold ucU.charge
    rw[min_eq_left hk]
    by_cases hi:i∈three f<;>simp only[hi,ite_true,ite_false,add_zero] at o ⊢ <;>
     interval_cases h:f.k i<;>simp at o ⊢<;>omega
   have hsumL:=Finset.sum_le_sum (fun i (_:i∈Az z)=> hsite i)
   rw[Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_filter,
    Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr (forced z hz),
    Finset.sum_const,Finset.sum_const,← Finset.mul_sum] at hsumL
   simp only[nsmul_eq_mul] at hsumL
   have hcg:=urQ f kcap (Az z)
   have hgg:=gap z hz
   rw[← hcg] at hgg
   have hfl:wY-1≤f.WF:=f.lower
   have hintW:(ubm Q wY:ℤ) ≤
     (9246*A6430-1+2592*((three f).card:ℤ))+1154*((f.WF:ℤ)-1048574):=by
    have:=Int.ofNat_le.mpr hwt
    push_cast [Nat.cast_sub hfl] at this
    rw[hWint,← h3eq,show ((wY-1:ℕ):ℤ)=1048574 by decide] at this
    exact this
   push_cast at hsumL ⊢
   linarith only[hsumL,hintW,hgg]
  exact ⟨Q,qn,qd.trans (by decide),hSeed,hWmax,hRoot,hDef⟩
 ·right
  have result:=uCH2 q hq (f.WF-5242874) (count f.k 0) (count f.k 1) (count f.k 3) vCap vn hpass
  omega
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
private theorem uvr {R:Type} [Fintype R] (m s b J T:ℕ)
  (lo:2*m≤ J+s) (hi:b≤ m) (n:ℕ) (g:R→ℕ)
  (cnt:Fintype.card R=n) (eq: ∀j,g j=m):
  (∑j,Fintype.card (ubo.Tests (g j) s b J T)) =
  n*(feeRows m s b J*(T+1)):=by
 simp only[eq,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,cnt,
  ubo.card_tests m s b J T lo hi]
 rfl
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
attribute [local irreducible] rankKerD localMoment
namespace uAZB
private theorem uow:
  affineMoments 1048575 2483 29409 2484 =
   ![3086370,5108971140,0,5357136858639930,9977667399216869625,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem u2C:
  affineMoments 1048575 2483 29409 29408 =
   ![69952124,1071316858278,0,1123355989117247762,22072494114174767977683,0,0,0]:=by
 apply udB 1048575 2483 29409 2484 13462 0 2483 0 2484 0 0 (by decide) _ _ uow
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uox:
  affineMoments 1048575 2483 29409 29409 =
   ![69954607,1071389878342,0,1123432556127775159,22074745796820357668659,0,0,0]:=by
 rw[show (29409:ℕ)=29408+1 by decide,momentsNext,u2C]
 decide +kernel
private theorem uoy:
  moments 1048575 2483 29409 =
   (69954607,1071389878342,1123432556127775159,22074745796820357668659):=by
 rw[uj1,uox];rfl
private theorem uot:
  affineMoments 1048575 2482 29404 2483 =
   ![3083886,5102803368,0,5350669490198916,9961608923377831863,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem u2B:
  affineMoments 1048575 2482 29404 29403 =
   ![69912786,1070522548348,0,1122523095664641376,22052356616707461917803,0,0,0]:=by
 apply udB 1048575 2482 29404 2483 13460 0 2482 0 2483 0 0 (by decide) _ _ uot
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uou:
  affineMoments 1048575 2482 29404 29404 =
   ![69915268,1070595526594,0,1122599618825861905,22054606627216829131990,0,0,0]:=by
 rw[show (29404:ℕ)=29403+1 by decide,momentsNext,u2B]
 decide +kernel
private theorem uov:
  moments 1048575 2482 29404 =
   (69915268,1070595526594,1122599618825861905,22054606627216829131990):=by
 rw[uj1,uou];rfl
private theorem uuX:
  rankKerD 10199 2483=229456856670∧localMoment 10199 2483=1758103938543415:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uuW:
  rankKerD 10199 2482=229375069584∧localMoment 10199 2482=1757394100965417:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem u4Y:
  rankKerD 10197 2483=229361712543∧localMoment 10197 2483=1757070804283107:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uuT:
  rankKerD 10196 2482=229232414583∧localMoment 10196 2482=1755845175466908:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uuS:
  rankKerD 10429 2483=240530950835∧localMoment 10429 2483=1879637655436835:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uuR:
  rankKerD 10427 2482=240347597970∧localMoment 10427 2482=1877799055125981:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem u4X:
  rankKerD 10195 2483=229266588284∧localMoment 10195 2483=1756038075210791:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uuQ:
  rankKerD 10193 2482=229089804267∧localMoment 10193 2482=1754297161184919:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uuV:
  rankKerD 13463 2483=411206738238∧localMoment 13463 2483=4041782868957495:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uuU:
  rankKerD 13460 2482=410864547351∧localMoment 13460 2482=4037454325062300:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
noncomputable def ufJ {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q):ℕ:=
 20390*A6430+468*(regular f).card+2*235440+6540*(three f).card -
  2*(f.WF-5242874)-1
noncomputable def ucC {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 if f.k i=0 then 10199
 else if f.k i=1 then 10197
 else if f.k i=2 then (if i∈regular f then 10429 else 10195)
 else 13463
noncomputable def ufg {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 if i∈regular f then 234 else 0
def uc6 (q T H m k:ℕ):ℤ:=
 (rankKerD m 2483:ℤ)*(T+1)-q*localMoment m 2483 -
  ((rankKerD (m-k) 2482:ℤ)*((T:ℤ)-H+1)-q*localMoment (m-k) 2482)
def uhE (q T H:ℕ) (n₀ n₁ n₃ nᵣ nₑ:ℕ):ℤ:=
 (n₀:ℤ)*uc6 q T H 10199 0 +
 (n₁:ℤ)*uc6 q T H 10197 1 +
 (nₑ:ℤ)*uc6 q T H 10195 2 +
 (nᵣ:ℤ)*uc6 q T H 10429 2 +
 (n₃:ℤ)*uc6 q T H 13463 3
def ueB (q:ℕ) (W WF:ℤ) (H n₀ n₁ n₃ nᵣ nₑ:ℕ):ℤ:=
 let T:=786195388*q
 ((W+1)*(((T:ℤ)+1)*69954607-q*1071389878342) -
  (((T:ℤ)+1)*1123432556127775159-q*22074745796820357668659)) -
 ((W-WF+2)*(((T:ℤ)-H+1)*69915268-q*1070595526594) -
  (((T:ℤ)-H+1)*1122599618825861905-q*22054606627216829131990)) -
 2*(uhE q T H n₀ n₁ n₃ nᵣ nₑ +
  (nᵣ:ℤ)*(feeRows 10429 2483 234 29408:ℤ)*((T:ℤ)+2483*H+1))
def ug6 (q:ℕ) (upper:Bool) (t n₀ n₁ n₃ nₑ:ℤ):ℤ:=
 if q=1 then
  if upper=false then
   -18438900260194871116327+54904136034660412*t+149370412473854670*n₀+74665783924011100*n₁ -57814042155013694*n₃+176384048100*nₑ
  else
   -18438265662280581933721+54904127225336644*t+149370509807220702*n₀+74665893240397216*n₁ -57809985611965850*n₃+297679700760*nₑ
 else
  if upper=false then
   -36877800496939538355316+109808271999484234*t+298740824757715478*n₀+149331567753050086*n₁ -115628084236490708*n₃+352768096200*nₑ
  else
   -36876531301110959990104+109808254380836698*t+298741019424447542*n₀+149331786385822318*n₁ -115619971150395020*n₃+595359401520*nₑ
theorem unk (q:ℕ) (hq:q=1∨q=2) (upper:Bool)
  (t:ℤ) (n₀ n₁ n₃ nᵣ nₑ:ℕ) (partition:n₀+n₁+n₃+nᵣ+nₑ=2097152):
  ueB q (20390*A6430-1+468*(nᵣ:ℤ)+2*(235440-t)+6540*(n₃:ℤ))
   (t+5242874) ((if upper then 42 else 0)*q) n₀ n₁ n₃ nᵣ nₑ =
  ug6 q upper t n₀ n₁ n₃ nₑ:=by
 have part:(nᵣ:ℤ)=2097152-(n₀:ℤ)-n₁-n₃-nₑ:=by omega
 rcases hq with rfl | rfl<;>cases upper <;>
  norm_num[ueB,ug6,uhE,uc6,feeRows,A6430,
   uuX.1,uuX.2,uuW.1,uuW.2,
   u4Y.1,u4Y.2,uuT.1,uuT.2,
   uuS.1,uuS.2,uuR.1,uuR.2,
   u4X.1,u4X.2,uuQ.1,uuQ.2,
   uuV.1,uuV.2,uuU.1,uuU.2,part] <;>
  ring
private theorem usC (q:ℕ) (W WF:ℤ) (H n₀ n₁ n₃ nᵣ nₑ:ℕ)
  (hp:0<q) (hi:H≤42*q)
  (p0:0<ueB q W WF 0 n₀ n₁ n₃ nᵣ nₑ)
  (p1:0<ueB q W WF (42*q) n₀ n₁ n₃ nᵣ nₑ):
  0<ueB q W WF H n₀ n₁ n₃ nᵣ nₑ:=by
 have eq:(42*(q:ℤ))*ueB q W WF H n₀ n₁ n₃ nᵣ nₑ =
   ((42*(q:ℤ))-H)*ueB q W WF 0 n₀ n₁ n₃ nᵣ nₑ +
   (H:ℤ)*ueB q W WF (42*q) n₀ n₁ n₃ nᵣ nₑ:=by
  unfold ueB uhE uc6
  push_cast;ring
 by_contra! hle
 have hL:42*(q:ℤ)*ueB q W WF H n₀ n₁ n₃ nᵣ nₑ≤0:=
  mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
 have h1:0≤(H:ℤ):=Int.natCast_nonneg H
 have h2:0≤42*(q:ℤ)-H:=by omega
 rcases (show 0<(H:ℤ)∨0<42*(q:ℤ)-H by omega) with a | a
 ·have:=mul_pos a p1;have:=mul_nonneg h2 p0.le;omega
 ·have:=mul_pos a p0;have:=mul_nonneg h1 p1.le;omega
def ulO (q:ℕ) (t n₀ n₁ n₃ nₑ:ℤ):Prop:=
 0<ug6 q false t n₀ n₁ n₃ nₑ ∧
 0<ug6 q true t n₀ n₁ n₃ nₑ
theorem usD (q:ℕ) (hq:q=1∨q=2)
  (t n₀ n₁ n₃ nₑ:ℕ) (h3:n₃≤t) (hv:n₃≤97615) (hfail: ¬ulO q t n₀ n₁ n₃ nₑ):
  1000*t+1360*(n₀+n₁)≤335856000+1053*n₃:=by
 have result:1000*t+1360*(n₀+n₁)≤335856000+1053*n₃:=by
  unfold ulO at hfail
  push Not at hfail
  by_cases h0:0<ug6 q false t n₀ n₁ n₃ nₑ
  ·have h1:=hfail h0
   rcases hq with rfl | rfl<;>unfold ug6 at h1<;>omega
  ·have h1:ug6 q false t n₀ n₁ n₃ nₑ≤0:=le_of_not_gt h0
   rcases hq with rfl | rfl<;>unfold ug6 at h1<;>omega
 exact result
def uj2 (u₀ u₁:I→K) (q:ℕ) (S:Finset K) (P:K→K[X]) (Az:K→Finset I):Prop:=
 ∃ (Q:BiPoly (Polynomial K)) (E:Finset K),Q≠0∧Q.natDegree≤39340 ∧
  E.card≤2097152*(42*q) ∧
  (∀ j a,((Q.coeff j).coeff a).natDegree≤786299674*q) ∧
  ubm Q wY≤42283845463 ∧
  (∀ z∈S,z ∉ E→BCHKSSubstitutionVanish.triEval Q z (P z)=0) ∧
  (∀ z∈S,(ubm Q wY:ℤ) -
   (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(10198:ℤ)*((Az z).card-(A6430:ℤ))≤235694999)
private theorem un8 (W q T:ℕ) (h:1048575*29408≤W) (r:q*29408≤T+1):
  (linearDimension 1048575 W 2483 q T 29408 1:ℤ) =
   ((W:ℤ)+1)*(((T:ℤ)+1)*69954607-q*1071389878342) -
    (((T:ℤ)+1)*1123432556127775159-q*22074745796820357668659):=by
 have ss:=ulF 1048575 W 2483 q T 29408 1 (by decide) (by decide) h r
 dsimp only at ss
 rw[uoy] at ss
 dsimp only at ss
 zify at ss
 linear_combination ss
private theorem un5 (W WF q T H:ℕ) (hW:WF≤W) (hT:H≤T)
  (h:1048575*29403≤W-WF) (r:q*29403≤T-H+1):
  (linearDimension 1048575 (W-WF) 2482 q (T-H) 29403 2:ℤ) =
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
  {w W WF s q T H J:ℕ} (hw:1<w) (hs:1≤s) (hH:H≤T)
  (x:I' ↪ K') (y:I'→K'[X]) (hy: ∀ i,(y i).natDegree≤q)
  (k m b:I'→ℕ) (reg:R'→I') (br:R'→ℕ)
  (R₀:Finset I') (extra:ℕ)
  (cover: ∀ i∈R₀,∃ r,reg r=i∧br r=extra)
  (marks: ∀ i,b i≠0 → ∃ r,reg r=i∧br r=b i)
  (fc:KerDIdx w WF 1→K'[X]) (F:ContactPoly (Polynomial K'))
  (heq:F = ∑ e,cC (fc e)*ucS e.1) (height:mixed q F≤H)
  (hirr:Irreducible F) (slope:F.natDegree=1) (inv:contactDeriv F=0)
  (fweight:wdeg w F≤WF) (hwf:w-1≤WF)
  (hirrK:Irreducible (liftCRat F)) (total:totalDegree F=5)
  (quartic:(F.coeff 1).natDegree=4) (fdeg: ∀ j,(F.coeff j).natDegree≤5)
  (ord: ∀ i,twOrdGE (localized (x i) (y i) fc) (k i))
  (exactOrd: ∀ i,∃ a b,a+b=k i∧twCoeff (localized (x i) (y i) fc) a b≠0)
  (kreg: ∀ r,k (reg r)=2) (regF: ∀ r,evalXAt (F.coeff 1) (x (reg r))≠0)
  (surplus:(∑ i,Fintype.card (Seeds (m i) s q T)) +
    (∑ r,Fintype.card (ubo.Tests (m (reg r)) s (br r) J (T+s*H))) +
    Fintype.card (TotalSlots w (W-wdeg w F) (s-1) q (T-mixed q F) (J-5)) <
   Fintype.card (TotalSlots w W s q T J) +
    (∑ i,Fintype.card (Seeds (m i-k i) (s-1) q (T-H)))):
  ∃ (Q:BiPoly (Polynomial K')) (E:Finset K'),Q≠0∧Q.natDegree≤J+4*s ∧
   E.card≤Fintype.card R'*H∧(∀ j a,((Q.coeff j).coeff a).natDegree≤T+s*H) ∧
   ubm Q w+2*extra*R₀.card≤W+s*(WF-(w-1)) ∧
   (∀ i,resultantOrder (m i) (k i) s≤lineOrd Q (x i) (y i)+(if i∈R₀ then 2*extra else 0)) ∧
   ∀ z ∉ E,∀ (P:K'[X]) (Az:Finset I'),P.natDegree≤w→evalContact (ubu F z) P=0 →
    (∀ i,i∈Az↔P.eval (x i)=(y i).eval z) →
    W<(∑ i,if i∈Az then 2*m i else 2*b i) →
    BCHKSSubstitutionVanish.triEval Q z P=0:=by
 let JB:=W/(w-1)
 have exRows:Fintype.card (ExceptionalRows Empty s JB T H Empty.elim)=0:=by
  simp only[ExceptionalRows,Fintype.card_sigma,Fintype.sum_empty]
 have exCols:Fintype.card (ExceptionalColumns Empty s JB T H Empty.elim Empty.elim)=0:=by
  simp only[ExceptionalColumns,Fintype.card_sigma,Fintype.sum_empty]
 have hae:
   (∑ i,Fintype.card (Seeds (m i) s q T)) +
    (∑ r,Fintype.card (ubo.Tests (m (reg r)) s (br r) J (T+s*H))) +
    Fintype.card (ExceptionalRows Empty s JB T H Empty.elim) +
    Fintype.card (TotalSlots w (W-wdeg w F) (s-1) q (T-mixed q F) (J-5)) <
   Fintype.card (TotalSlots w W s q T J) +
    (∑ i,Fintype.card (Seeds (m i-k i) (s-1) q (T-H))) +
    Fintype.card (ExceptionalColumns Empty s JB T H Empty.elim Empty.elim):=by
  rw[exRows,exCols,add_zero,add_zero]
  exact surplus
 obtain ⟨u,v,n,td,pr,re,_⟩:=interpolate hw hs hH (le_refl JB) x y hy k m reg
  (Empty.elim:Empty→I') br Empty.elim fc F heq height hirr slope inv hirrK total fdeg ord exactOrd
  Empty.elim Empty.elim Empty.elim (fun x=> x.elim) (fun x=> x.elim)
  (fun x=> x.elim) (fun x=> x.elim) hae
 have deg:=udj.uq4 F (source q T u) s J (fdeg 0) quartic.le td
 exact urR hw hs x y reg (Empty.elim:Empty→I')
  R₀ extra k m b br Empty.elim Empty.elim cover (fun i hi=> Or.inl (marks i hi))
  fc F heq height hirr slope inv fweight hwf quartic ord kreg regF
  u v n deg pr re Empty.elim (fun x=> x.elim) (fun x=> x.elim)
private theorem un7 {u₀ u₁:I→K} {q:ℕ}
  (f:Model u₀ u₁ q) (T H:ℕ) (kcap: ∀ i,f.k i≤3):
  let exc2:=Finset.univ.filter fun i:I=> f.k i=2∧i ∉ regular f
  (∑ i:I,uc6 q T H (ucC f i) (f.k i)) =
   uhE q T H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card:=by
 dsimp only
 let s0:=Finset.univ.filter fun i:I=> f.k i=0
 let s1:=Finset.univ.filter fun i:I=> f.k i=1
 let s2e:=Finset.univ.filter fun i:I=> f.k i=2∧i ∉ regular f
 let s2r:=regular f
 let s3:=Finset.univ.filter fun i:I=> f.k i=3
 have hpart: ∀ i:I,
   uc6 q T H (ucC f i) (f.k i) =
   (if i∈s0 then uc6 q T H 10199 0 else 0) +
   (if i∈s1 then uc6 q T H 10197 1 else 0) +
   (if i∈s2e then uc6 q T H 10195 2 else 0) +
   (if i∈s2r then uc6 q T H 10429 2 else 0) +
   (if i∈s3 then uc6 q T H 13463 3 else 0):=by
  intro i
  have hk:=kcap i
  have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=> h (Finset.mem_filter.mp hr).2.1
  interval_cases hki:f.k i
  ·have nr:=notreg (by decide);simp[s0,s1,s2e,s2r,s3,hki,nr,ucC]
  ·have nr:=notreg (by decide);simp[s0,s1,s2e,s2r,s3,hki,nr,ucC]
  ·by_cases hr:i∈regular f<;>simp[s0,s1,s2e,s2r,s3,hki,hr,ucC]
  ·have nr:=notreg (by decide);simp[s0,s1,s2e,s2r,s3,hki,nr,ucC]
 simp only[hpart,Finset.sum_add_distrib,← Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
 rfl
private theorem un6 {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q)
  (kcap: ∀ i,f.k i≤3) (wfLo:5242874≤f.WF) (wfHi:f.WF≤5695538)
  (Az:Finset I) (many:A6430≤Az.card) (forced:three f ⊆ Az)
  (gapLo:0≤G_val f.WF f.k Az):
  ufJ f < ∑ i:I,if i∈Az then 2*ucC f i else 2*ufg f i:=by
 have hsplit (i:I):
   ((if i∈Az then 2*ucC f i else 2*ufg f i:ℕ):ℤ) =
    (if i∈regular f then (468:ℤ) else 0) +
    (if i∈three f then (6536:ℤ) else 0) +
    (if i∈Az then (20390:ℤ)+(if f.k i=0 then 8 else 0)+(if f.k i=1 then 4 else 0) else 0):=by
  have hk:=kcap i
  have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=> h (Finset.mem_filter.mp hr).2.1
  by_cases hA:i∈Az
  ·interval_cases hki:f.k i
   ·have nr:=notreg (by decide);simp[hA,nr,three,hki,ucC]
   ·have nr:=notreg (by decide);simp[hA,nr,three,hki,ucC]
   ·by_cases hr:i∈regular f<;>simp[hA,hr,three,hki,ucC]
   ·have nr:=notreg (by decide);simp[hA,nr,three,hki,ucC]
  ·have n3:i ∉ three f:=fun h3=> hA (forced h3)
   by_cases hr:i∈regular f<;>simp[hA,hr,n3,ufg]
 have hsum:((∑ i:I,if i∈Az then 2*ucC f i else 2*ufg f i:ℕ):ℤ) =
   468*((regular f).card:ℤ)+6536*((three f).card:ℤ)+20390*(Az.card:ℤ) +
   8*((Az.filter fun i=> f.k i=0).card:ℤ) +
   4*((Az.filter fun i=> f.k i=1).card:ℤ):=by
  rw[Nat.cast_sum]
  simp only[hsplit,Finset.sum_add_distrib,← Finset.sum_filter,
   Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
  ring
 have ha3:(Az.filter fun i=> 3≤f.k i).card=(three f).card:=by
  have heq:(Az.filter fun i=> 3≤f.k i)=three f:=by
   ext i
   simp only[Finset.mem_filter,three,Finset.mem_univ,true_and]
   have hk:=kcap i
   constructor
   ·intro h;omega
   ·intro h;exact ⟨forced (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩),by omega⟩
  rw[heq]
 have hapart:(Az.filter fun i=> f.k i=0).card+(Az.filter fun i=> f.k i=1).card +
   (Az.filter fun i=> f.k i=2).card+(Az.filter fun i=> 3≤f.k i).card=Az.card:=by
  have hp: ∀ i∈Az,
    (if f.k i=0 then 1 else 0)+(if f.k i=1 then 1 else 0) +
    (if f.k i=2 then 1 else 0)+(if 3≤f.k i then 1 else 0)=1:=by
   intro i _;have:=kcap i;interval_cases f.k i<;>decide
  have hs:=Finset.sum_congr (s₁:=Az) rfl hp
  simp only[Finset.sum_add_distrib,Finset.sum_ite,Finset.sum_const_zero,add_zero,
   Finset.sum_const,smul_eq_mul,mul_one] at hs
  exact hs
 have hG:G_val f.WF f.k Az =
   (f.WF:ℤ)-1048574+((Az.filter fun i=> f.k i=0).card:ℤ) -
    ((Az.filter fun i=> f.k i=1).card:ℤ)-3*((Az.filter fun i=> f.k i=2).card:ℤ) -
    5*((three f).card:ℤ):=by
  unfold G_val
  rw[ha3,show ((wY-1:ℕ):ℤ)=1048574 by decide]
  push_cast
  ring
 have hW:(ufJ f:ℤ) =
   20390*A6430-1+468*((regular f).card:ℤ) +
    2*(235440-((f.WF-5242874:ℕ):ℤ))+6540*((three f).card:ℤ):=by
  unfold ufJ A6430
  omega
 apply Int.ofNat_lt.mp
 rw[hsum,hW]
 rw[hG] at gapLo
 change (A6430:ℕ)≤Az.card at many
 have hA:(1476580:ℤ)≤(Az.card:ℤ):=by exact_mod_cast many
 have hpartZ:((Az.filter fun i=> f.k i=0).card:ℤ) +
   ((Az.filter fun i=> f.k i=1).card:ℤ)+((Az.filter fun i=> f.k i=2).card:ℤ) +
   ((three f).card:ℤ)=(Az.card:ℤ):=by
  rw[← ha3];exact_mod_cast hapart
 have hA6430:(A6430:ℤ)=1476580:=rfl
 rw[hA6430]
 have hwfZ:((f.WF-5242874:ℕ):ℤ)=(f.WF:ℤ)-5242874:=by omega
 rw[hwfZ]
 linarith only[gapLo,hA,hpartZ]
private theorem usE (wf nr n₃:ℕ) (hwfLo:5242874≤wf) (hwfHi:wf≤5695538)
  (hnr:2097152-243774-292844≤nr):
  let W:=20390*1476580+468*nr+2*235440+6540*n₃-2*(wf-5242874)-1
  1048575*29408≤W∧1048575*29403≤W-wf∧wf≤W:=by
 dsimp only;omega
private theorem usF (wf nr n₃ Wq:ℕ) (hwfLo:5242874≤wf) (hwfHi:wf≤5695538)
  (hn₃:n₃≤97615)
  (hwt:Wq+468*nr ≤
   (20390*1476580+468*nr+2*235440+6540*n₃-2*(wf-5242874)-1) +
    2483*(wf-1048574)):
  Wq≤42283845463:=by
 omega
theorem usB {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874≤f.WF) (wfHi:f.WF≤5695538)
  (height:mixed q f.F≤42*q) (kcap: ∀ i,f.k i≤3)
  (h3:count f.k 3≤f.WF-5242874)
  (pCap:count f.k 0+count f.k 1≤243774+2*count f.k 3)
  (evCap:(Finset.univ.filter fun i:I=> f.k i=2∧i ∉ regular f).card +
   3*(three f).card≤292844)
  (vCap:(three f).card≤97615)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (deg: ∀ z∈S,(P z).natDegree≤wY)
  (van: ∀ z∈S,evalContact (ubu f.F z) (P z)=0)
  (many: ∀ z∈S,A6430≤(Az z).card)
  (agree: ∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
  (forced: ∀ z∈S,three f ⊆ Az z)
  (gapLo: ∀ z∈S,0≤G_val f.WF f.k (Az z))
  (gapHi: ∀ z∈S,G_val f.WF f.k (Az z)≤95000):
  uj2 u₀ u₁ q S P Az ∨
   (1000*(f.WF-5242874)+1360*(count f.k 0+count f.k 1)≤335856000+1053*count f.k 3):=by
 let exc2:=Finset.univ.filter fun i:I=> f.k i=2∧i ∉ regular f
 have h3eq:(three f).card=count f.k 3:=rfl
 have hpart:count f.k 0+count f.k 1+count f.k 3+(regular f).card+exc2.card=2097152:=by
  have hp: ∀ i:I,
    (if f.k i=0 then 1 else 0)+(if f.k i=1 then 1 else 0) +
    (if f.k i=3 then 1 else 0)+(if i∈regular f then 1 else 0) +
    (if f.k i=2∧i ∉ regular f then 1 else 0)=1:=by
   intro i
   have hk:=kcap i
   have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=> h (Finset.mem_filter.mp hr).2.1
   interval_cases hki:f.k i
   ·simp[notreg (by decide)]
   ·simp[notreg (by decide)]
   ·by_cases hr:i∈regular f<;>simp[hr]
   ·simp[notreg (by decide)]
  have hs:=Finset.sum_congr (s₁:=Finset.univ) rfl (fun i (_:i∈Finset.univ)=> hp i)
  simp only[Finset.sum_add_distrib,Finset.sum_ite,Finset.sum_const_zero,add_zero,
   Finset.sum_const,smul_eq_mul,mul_one,Finset.card_univ,BinaryLargeGap.index_card] at hs
  have hreg:(Finset.univ.filter fun i:I=> i∈regular f)=regular f:=by ext i;simp
  rw[hreg] at hs
  exact hs
 by_cases hpass:ulO q (f.WF-5242874:ℕ) (count f.k 0) (count f.k 1) (count f.k 3) exc2.card
 ·left
  let H:=mixed q f.F
  let T:=786195388*q
  let W:=ufJ f
  have hWint:(W:ℤ) =
    20390*A6430-1+468*((regular f).card:ℤ) +
    2*(235440-((f.WF-5242874:ℕ):ℤ))+6540*(count f.k 3:ℤ):=by
   dsimp only[W,ufJ,A6430]
   rw[h3eq]
   omega
  have hWFint:((f.WF-5242874:ℕ):ℤ)+5242874=(f.WF:ℤ):=by omega
  have hp0:0<ueB q W f.WF 0 (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card:=by
   have he:=unk q hq false (f.WF-5242874:ℕ) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card hpart
   rw[ite_eq_right Bool.false_ne_true,zero_mul,← hWint,hWFint] at he
   exact he.symm ▸ hpass.1
  have hp1:0<ueB q W f.WF (42*q) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card:=by
   have he:=unk q hq true (f.WF-5242874:ℕ) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card hpart
   rw[ite_eq_left rfl,← hWint,hWFint] at he
   exact he.symm ▸ hpass.2
  have hpos:0<ueB q W f.WF H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card:=
   usC q W f.WF H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card
    (by rcases hq with rfl | rfl<;>decide) height hp0 hp1
  have hT:H≤T:=height.trans (Nat.mul_le_mul_right q (by decide))
  have hEvCap':exc2.card+3*count f.k 3≤292844:=by rw[← h3eq];exact evCap
  have hRegLo:2097152-243774-292844≤(regular f).card:=by omega
  obtain ⟨hsr,hcr,hWle⟩:=usE f.WF (regular f).card (three f).card wfLo wfHi hRegLo
  have hrt:q*29408≤T+1:=by rcases hq with rfl | rfl<;>decide
  have hrc:q*29403≤T-H+1:=by rcases hq with rfl | rfl<;>omega
  have hloc (i:I):
    uc6 q T H (ucC f i) (f.k i) =
     (Fintype.card (Seeds (ucC f i) 2483 q T):ℤ) -
      Fintype.card (Seeds (ucC f i-f.k i) 2482 q (T-H)):=by
   have hd:ucC f i≤13463:=by unfold ucC;split_ifs<;>omega
   have hr1:q*(2483+2*ucC f i)≤T+1:=by rcases hq with rfl | rfl<;>omega
   have hr2:q*(2482+2*(ucC f i-f.k i))≤T-H+1:=by
    have:=Nat.sub_le (ucC f i) (f.k i)
    rcases hq with rfl | rfl<;>omega
   have a:=udb (ucC f i) 2483 q T hr1
   have b:=udb (ucC f i-f.k i) 2482 q (T-H) hr2
   unfold uc6
   zify [hT] at a b
   linarith only[a,b]
  have hlow:=(uki wY W 2483 q T 29408 (by decide) hsr).1
  have hhigh:=(uki wY (W-f.WF) 2482 q (T-H) 29403 (by decide) hcr).2
  have hse:=un8 W q T hsr hrt
  have hce:=un5 W f.WF q T H hWle hT hcr hrc
  let R:= ↥(regular f)
  have hRcard:Fintype.card R=(regular f).card:=Fintype.card_coe _
  have hRdepth (r:R):ucC f r.val=10429:=by
   have hr:=(Finset.mem_filter.mp r.property).2.1
   simp[ucC,hr,r.property]
  have hTestsSum:
    (∑ r:R,Fintype.card (ubo.Tests (ucC f r.val) 2483 234 29408 (T+2483*H))) =
     (regular f).card*(feeRows 10429 2483 234 29408*(T+2483*H+1)):=by
   exact uvr 10429 2483 234 29408 (T+2483*H) (by decide)
    (by decide) _ (fun r:R=> ucC f r.val) hRcard hRdepth
  have hsurp:
    (∑ i,Fintype.card (Seeds (ucC f i) 2483 q T)) +
     (∑ r:R,Fintype.card (ubo.Tests (ucC f r.val) 2483 234 29408 (T+2483*H))) +
     Fintype.card (TotalSlots wY (W-wdeg wY f.F) 2482 q (T-H) 29403) <
    Fintype.card (TotalSlots wY W 2483 q T 29408) +
     ∑ i,Fintype.card (Seeds (ucC f i-f.k i) 2482 q (T-H)):=by
   rw[f.fw,hTestsSum]
   have hlin:(linearDimension wY (W-f.WF) 2482 q (T-H) 29403 2:ℤ) +
     2*((∑ i,uc6 q T H (ucC f i) (f.k i)) +
      ((regular f).card:ℤ)*(feeRows 10429 2483 234 29408:ℤ)*((T:ℤ)+2483*H+1)) <
     (linearDimension wY W 2483 q T 29408 1:ℤ):=by
    rw[un7 f T H kcap]
    change (linearDimension 1048575 (W-f.WF) 2482 q (T-H) 29403 2:ℤ)+_ <
     (linearDimension 1048575 W 2483 q T 29408 1:ℤ)
    rw[hse,hce]
    unfold ueB at hpos
    dsimp only[T,H,W,exc2] at hpos ⊢
    linarith only[hpos]
   simp only[hloc,Finset.sum_sub_distrib,← Nat.cast_sum] at hlin
   have hcast:(((regular f).card*(feeRows 10429 2483 234 29408*(T+2483*H+1)):ℕ):ℤ) =
     ((regular f).card:ℤ)*(feeRows 10429 2483 234 29408:ℤ)*((T:ℤ)+2483*H+1):=by
    push_cast;ring
   omega
  obtain ⟨Q,E,qn,qd,exc,zcap,wt,ord,roots⟩:=usG
   (w:=wY) (W:=W) (WF:=f.WF) (s:=2483) (q:=q) (T:=T) (H:=H) (J:=29408)
   (by decide) (by decide) hT BinaryIRSProfile.domain (linePow u₀ u₁ q)
   (ubx.ugF u₀ u₁ q) f.k (ucC f) (ufg f)
   (Subtype.val:R→I) (fun _=> 234) (regular f) 234
   (fun i hi=> ⟨⟨i,hi⟩,rfl,rfl⟩)
   (fun i hi=> by
    by_cases hr:i∈regular f
    ·exact ⟨⟨i,hr⟩,rfl,by simp[ufg,hr]⟩
    ·exact (hi (by simp[ufg,hr])).elim)
   f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.fw.le f.lower f.lifted
   (urD f.F f.slope (f.degree 0) f.quartic) f.quartic f.degree f.ord f.exactOrd
   (fun r=> (Finset.mem_filter.mp r.property).2.1)
   (fun r=> (Finset.mem_filter.mp r.property).2.2) hsurp
  have hEcard:E.card≤2097152*(42*q):=by
   have hRle:Fintype.card R≤2097152:=by
    rw[hRcard];exact (Finset.card_le_univ _).trans (le_of_eq BinaryLargeGap.index_card)
   exact exc.trans (Nat.mul_le_mul hRle height)
  have hSeed: ∀ j a,((Q.coeff j).coeff a).natDegree≤786299674*q:=by
   intro j a
   have:T+2483*H≤786299674*q:=by dsimp only[T,H];omega
   exact (zcap j a).trans this
  have hWmax:ubm Q wY≤42283845463:=by
   have h1:ubm Q wY+468*(regular f).card ≤
     W+2483*(f.WF-1048574):=by simpa only [show wY-1=1048574 by decide] using wt
   exact usF f.WF (regular f).card (three f).card (ubm Q wY) wfLo wfHi vCap h1
  have hRoot: ∀ z∈S,z ∉ E→BCHKSSubstitutionVanish.triEval Q z (P z)=0:=by
   intro z hz he
   exact roots z he (P z) (Az z) (deg z hz) (van z hz)
    (fun i=> by rw[udz];exact agree z hz i)
    (un6 f kcap wfLo wfHi (Az z) (many z hz) (forced z hz) (gapLo z hz))
  have hDef: ∀ z∈S,(ubm Q wY:ℤ) -
    (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
    2*(10198:ℤ)*((Az z).card-(A6430:ℤ))≤235694999:=by
   intro z hz
   have hsite (i:I):
     (20396:ℤ)+2481*ucU.charge (f.k i) +
      (if i∈three f then (6540:ℤ) else 0) ≤
      lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):=by
    have o:=ord i
    have hk:=kcap i
    have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=> h (Finset.mem_filter.mp hr).2.1
    unfold resultantOrder ucC at o
    unfold ucU.charge
    rw[min_eq_left hk]
    interval_cases h:f.k i
    ·have nr:=notreg (by decide);simp[h,nr,three] at o ⊢;omega
    ·have nr:=notreg (by decide);simp[h,nr,three] at o ⊢;omega
    ·by_cases hr:i∈regular f<;>simp[h,hr,three] at o ⊢<;>omega
    ·have nr:=notreg (by decide);simp[h,nr,three] at o ⊢;omega
   have hsumL:=Finset.sum_le_sum (fun i (_:i∈Az z)=> hsite i)
   rw[Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_filter,
    Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr (forced z hz),
    Finset.sum_const,Finset.sum_const,← Finset.mul_sum] at hsumL
   simp only[nsmul_eq_mul] at hsumL
   have hcg:=urQ f kcap (Az z)
   have hgg:=gapHi z hz
   rw[← hcg] at hgg
   have hfl:wY-1≤f.WF:=f.lower
   have hintW:(ubm Q wY:ℤ)+468*((regular f).card:ℤ) ≤
     (20390*A6430-1+468*((regular f).card:ℤ) +
      2*(235440-((f.WF-5242874:ℕ):ℤ))+6540*((three f).card:ℤ)) +
     2483*((f.WF:ℤ)-1048574):=by
    have:=Int.ofNat_le.mpr wt
    push_cast [Nat.cast_sub hfl] at this
    rw[hWint,← h3eq,show ((wY-1:ℕ):ℤ)=1048574 by decide] at this
    linarith only[this]
   push_cast at hsumL ⊢
   change _≤(235694999:ℤ)
   dsimp only[A6430] at hintW ⊢
   omega
  exact ⟨Q,E,qn,qd.trans (by decide),hEcard,hSeed,hWmax,hRoot,hDef⟩
 ·right
  exact usD q hq (f.WF-5242874) (count f.k 0) (count f.k 1) (count f.k 3) exc2.card h3 vCap hpass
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
theorem u0L (D:ubN):finiteOnes D≤D.n1:=by
 change (uui D).card≤_
 unfold uui ubN.n1
 apply Finset.card_le_card
 intro i hi
 exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2.1⟩
end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.ZeroMiddle
end UnitBetaKernelZeroMiddleProfile
