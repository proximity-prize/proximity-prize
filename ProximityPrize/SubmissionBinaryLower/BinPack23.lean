import ProximityPrize.SubmissionBinaryLower.OuterLoad72
import ProximityPrize.SubmissionBinaryLower.Binary6407PointSurplus
import ProximityPrize.SubmissionBinaryLower.BinPack08
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 24000000
set_option maxRecDepth 12000
section
namespace ProximityPrize.SubmissionBinaryLower.uda
open Polynomial ubi ubw ucq
open ucK uck ucz ubo ujb
open udC ukL ucV BCHKSSubstitutionVanish
open scoped BigOperators Classical
set_option maxHeartbeats 2600000
set_option maxRecDepth 5500
local notation (priority := high) "X" => Polynomial.X
variable {K:Type} [Field K] [CharP K 2] {I R E:Type*} [Fintype I] [Fintype R]
theorem uBXI {w W WF s q T H J:ℕ}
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
  (kreg:∀ r,k (reg r)=2∨k (reg r)=1∧und.quartic F (x (reg r))=0)
  (regF: ∀ r,evalXAt (F.coeff 1) (x (reg r))≠0)
  (u:Global K w W s q T) (v:Aux K m k s 1 q T H)
  {hE:(K[X])[X]} {bd:ℕ} (payment:uiU.Paid F (source q T u) hE bd)
  (proper:resultant F (source q T u) 1 s≠0)
  (qcap:(resultant F (source q T u) 1 s).natDegree≤ J+4*s)
  (primary: ∀ i,twOrdGE (localized (x i) (y i) (decode (width q T) u)-
    localized (x i) (y i) fc*multiplier (decode (localWidth q (T-H)) (v i))) (m i))
  (regTests: ∀ r,∀ l< br r,∀ j,resultantOrder (m (reg r)) (k (reg r)) s≤2*l+j→j≤ J+4*s →
   ((ubo.phi F (x (reg r)) (y (reg r)) u).coeff j).coeff (2*l)=0)
  (L:E→ Fibre K)
  (exForm: ∀ r,(localized (x (ex r)) (y (ex r)) fc).coeff 0=
   (X:Fibre K)^(er r)*L r)
  (exTests: ∀ r,remainderConditions (localized (x (ex r)) (y (ex r)) fc)
   ((X:Fibre K)^(er r)) (L r) (be r) (ug8.localSource (x (ex r)) (y (ex r)) u)):
  ∃ excluded:Finset K,excluded.card≤ Fintype.card R*H ∧
   (∀ j a,(((resultant F (source q T u) 1 s).coeff j).coeff a).natDegree≤ T+s*H) ∧
   (∀ i,OrdGE (resultant F (source q T u) 1 s) (x i) (y i) (resultantOrder (m i) (k i) s)) ∧
   ∀ z∉excluded,uiU.Clear x F hE z→∀ P:K[X],P.natDegree≤ w→evalContact (ubu F z) P=0 →
    W<2*bd*hE.natDegree+(∑ i,if P.eval (x i)=(y i).eval z then 2*m i else 2*b i) →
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
 have mk (r:R):=uADK.either hw0 (x (reg r)) (y (reg r)) fc F heq
   (ord (reg r)) slope inv quartic.le (kreg r)
 obtain ⟨excluded,count,safe⟩:=uADK.excluded F q H height
  (fun r:R=>x (reg r)) (fun r:R=>k (reg r)) Finset.univ
  (fun r _=>uADK.nonzero F _ _ _ (regF r) (mk r))
 have loc (r:R):C ((X:(Polynomial K)[X])-C (C (x (reg r))))^(2*br r)∣Q:=by
  apply ut1.uAUq F G (x (reg r)) (y (reg r)) (br r) s J (resultantOrder (m (reg r)) (k (reg r)) s)
   slope.le Gs inv Gi _ qcap (ordR (reg r)) (regTests r)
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
 intro z hz hzE P pd onF load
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
   exact uADK.miss F G (x (reg r)) (y (reg r)) z P s (br r) (k (reg r))
    slope.le Gs onF (mk r) (safe z hz r (Finset.mem_univ _)) (hr.symm ▸ h) (loc r)
  ·have dep:be r=b (ex r):=dE.trans (congrArg b hr).symm
   rw[←hr,←dep]
   exact u9N.uATK (x (ex r)) (y (ex r)) z P fc (decode (width q T) u)
    (er r) (be r) (L r) (exForm r) (exTests r) (heq ▸ onF) (hr.symm ▸ h)
 have dG:=uy6 w W hw.le (ubu G z) P pd
  (urK.uzR w W G Gw z)
 have vanish:=uiU.uD2H x _ n pow hzE (payment.lift z hzE.lead P onF) (dG.trans_lt load)
 exact uxP F G 1 s slope.le Gs (by omega) z P onF vanish
end ProximityPrize.SubmissionBinaryLower.uda
namespace ProximityPrize.SubmissionBinaryLower.uda
open Polynomial ubi ubw ucq
open ucK uck ucz ubo ujb
section
open udC ukL ucV BCHKSSubstitutionVanish
open scoped BigOperators Classical
set_option maxHeartbeats 1950000
set_option maxRecDepth 5500
local notation (priority := high) "X" => Polynomial.X
open ucT.Weighted umc up3
variable {K:Type} [Field K] [CharP K 2] {I R E:Type*} [Fintype I] [DecidableEq I] [Fintype R]
theorem uBdn {w W WF s q T H J:ℕ}
  (hw:1< w) (hs:1≤ s)
  (x:I↪K) (y:I→ K[X]) (reg:R→ I) (ex:E→ I)
  (regularSites:Finset I) (depth:ℕ)
  (k m b:I→ℕ) (br:R→ℕ) (be er:E→ℕ)
  (cover: ∀ i∈regularSites,∃ r,reg r=i∧br r=depth)
  (mark: ∀ i,b i≠0 →
   (∃ r:R,reg r=i∧br r=b i)∨(∃ r:E,ex r=i∧be r=b i))
  (fc:KerDIdx w WF 1→ K[X]) (F:ContactPoly (Polynomial K))
  (heq:F=∑ e,cC (fc e)*ucS e.1) (height:mixed q F≤ H)
  (irr:Irreducible F) (slope:F.natDegree=1) (inv:contactDeriv F=0)
  (fweight:wdeg w F≤ WF) (hwf:w-1≤ WF)
  (quartic:(F.coeff 1).natDegree=4)
  (ord: ∀ i,twOrdGE (localized (x i) (y i) fc) (k i))
  (kreg:∀ r,k (reg r)=2∨k (reg r)=1∧und.quartic F (x (reg r))=0)
  (regF: ∀ r,evalXAt (F.coeff 1) (x (reg r))≠0)
  (u:Global K w W s q T) (v:Aux K m k s 1 q T H)
  {hE:(K[X])[X]} {bd:ℕ} (payment:uiU.Paid F (source q T u) hE bd)
  (proper:resultant F (source q T u) 1 s≠0)
  (qcap:(resultant F (source q T u) 1 s).natDegree≤ J+4*s)
  (primary: ∀ i,twOrdGE (localized (x i) (y i) (decode (width q T) u)-
    localized (x i) (y i) fc*multiplier (decode (localWidth q (T-H)) (v i))) (m i))
  (regTests: ∀ r,∀ l< br r,∀ j,resultantOrder (m (reg r)) (k (reg r)) s≤2*l+j→j≤ J+4*s →
   ((ubo.phi F (x (reg r)) (y (reg r)) u).coeff j).coeff (2*l)=0)
  (L:E→ Fibre K)
  (exForm: ∀ r,(localized (x (ex r)) (y (ex r)) fc).coeff 0=
   (X:Fibre K)^(er r)*L r)
  (exTests: ∀ r,remainderConditions (localized (x (ex r)) (y (ex r)) fc)
   ((X:Fibre K)^(er r)) (L r) (be r) (ug8.localSource (x (ex r)) (y (ex r)) u)):
  ∃ (Q':BiPoly (Polynomial K)) (excluded:Finset K),Q'≠0∧Q'.natDegree≤ J+4*s ∧
   excluded.card≤ Fintype.card R*H ∧
   (∀ j a,((Q'.coeff j).coeff a).natDegree≤ T+s*H) ∧
   ubm Q' w+2*depth*regularSites.card≤ W+s*(WF-(w-1)) ∧
   (∀ i,resultantOrder (m i) (k i) s≤
    lineOrd Q' (x i) (y i)+(if i∈regularSites then 2*depth else 0)) ∧
   ∀ z∉excluded,uiU.Clear x F hE z→∀ (P:K[X]) (fits:Finset I),P.natDegree≤ w→evalContact (ubu F z) P=0 →
    (∀ i,i∈fits↔P.eval (x i)=(y i).eval z) →
    W<2*bd*hE.natDegree+(∑ i,if i∈fits then 2*m i else 2*b i) →
    BCHKSSubstitutionVanish.triEval Q' z P=0:=by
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
 have loc (i:I) (hi:i∈regularSites):
   C ((X:(Polynomial K)[X])-C (C (x i)))^(2*depth)∣Q:=by
  obtain ⟨r,hr,hb⟩:=cover i hi
  rw[←hr,←hb]
  apply ut1.uAUq F G (x (reg r)) (y (reg r)) (br r) s J (resultantOrder (m (reg r)) (k (reg r)) s)
   slope.le Gs inv Gi _ qcap (ordR (reg r)) (regTests r)
  rintro ⟨a,h⟩
  exact regF r (by simp[evalXAt,h])
 obtain ⟨excluded,loss,zcap,_,captures⟩:=uBXI hw hs x y reg ex k m b br be er
  mark fc F heq height irr slope inv quartic ord kreg regF u v payment proper qcap primary regTests L exForm exTests
 obtain ⟨Q',qn,eq⟩:=factored x regularSites depth Q proper loc
 have ln:=loc_ne x regularSites depth
 have qp:Q'.natDegree≤ J+4*s:=by
  change Q.natDegree≤ J+4*s at qcap
  rw[eq,natDegree_mul ln qn] at qcap
  omega
 have weight:ubm Q' w+2*depth*regularSites.card≤ W+s*(WF-(w-1)):=by
  have h:ubm Q w≤ W+s*(WF-(w-1)):=by
   simpa only [one_mul] using
    uu4 F G w WF W 1 s fweight Gw (by simpa using hwf)
  rw[eq,uwM _ _ _ ln qn,uAQC,add_comm] at h
  exact h
 refine ⟨Q',excluded,qn,qp,loss,u8K Q _ Q' proper eq _ zcap,weight,?_,?_⟩
 ·intro i
  have hr:=uAWp x regularSites depth i (y i) Q Q' qn eq
  have ho:resultantOrder (m i) (k i) s≤ lineOrd Q (x i) (y i):=
   (ordGE_iff proper _ _ _).mp (ordR i)
  omega
 ·intro z hz hzE P fits pd onF agree load
  have load':W<2*bd*hE.natDegree+(∑ i,if P.eval (x i)=(y i).eval z then 2*m i else 2*b i):=by
   refine load.trans_le (Nat.add_le_add_left (Finset.sum_le_sum ?_) _)
   intro i _
   by_cases h:i∈fits
   ·simp only[ite_eq_left h,ite_eq_left ((agree i).mp h),le_refl]
   ·simp only[ite_eq_right h,ite_eq_right (fun e=> h ((agree i).mpr e)),le_refl]
  have root:BCHKSSubstitutionVanish.triEval Q z P=0:=captures z hz hzE P pd onF load'
  rw[eq,uiw.u89] at root
  exact (mul_eq_zero.mp root).resolve_left (curve_ne x regularSites depth z P)
end
end ProximityPrize.SubmissionBinaryLower.uda
end
section
section
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
namespace ProximityPrize.SubmissionBinaryLower.uiU
open Polynomial ubi uck ucK
open scoped BigOperators Classical
noncomputable section
variable {K:Type} [Field K] [CharP K 2]
local notation "A" => Polynomial K
local notation "B" => Polynomial (Polynomial K)
local notation "P" => ContactPoly (Polynomial K)
local notation (priority:=high) "X" => Polynomial.X
open u3V udR
local notation "ι" => algebraMap (Polynomial K) (RatFunc K)
def Rel (a b:B):Prop:=IsRelPrime (a.map ι) (b.map ι)
theorem peak.dvd {p r:B} {H:ℕ} (hp:peak p H) (pn:p≠0) (dv:r∣p):peak r H:=by
 obtain ⟨t,rt⟩:=dv
 have h:seedDegree p≤H:=(uur ..).mpr hp
 have m:=rt ▸ pn
 rw[rt,uAWx (left_ne_zero_of_mul m) (right_ne_zero_of_mul m)] at h
 exact (uur ..).mp ((Nat.le_add_right _ _).trans h)
theorem rel_good {a b:B} {H:ℕ} (an:a≠0) (bn:b≠0) (pa:peak a H) (pb:peak b H)
 (cop:Rel a b):
 ∃ E:Finset K,E.card≤(a.natDegree+b.natDegree+2)*H ∧ ∀ z∉E,
  atSeed a z≠0 ∧ (atSeed a z).natDegree=a.natDegree ∧ IsCoprime (atSeed a z) (atSeed b z):=by
 let r:=resultant a b a.natDegree b.natDegree
 let d:=a.leadingCoeff*b.leadingCoeff*r
 have rn:r≠0:=u8Z a b an bn cop
 have dn:d≠0:=mul_ne_zero (mul_ne_zero (leadingCoeff_ne_zero.mpr an) (leadingCoeff_ne_zero.mpr bn)) rn
 have dx (p:B) (hp:peak p H):ukp.wdegBi 0 p≤H:=by
  apply (ukp.uoe 0 H p).mpr
  intro j i nz
  simpa only [Nat.mul_zero,Nat.add_zero] using (le_natDegree_of_ne_zero nz).trans (hp j)
 have rh:r.natDegree≤b.natDegree*H+a.natDegree*H:=
  (ukp.urX 0 H H _ _ a b (dx a pa) (dx b pb) le_rfl le_rfl).trans (Nat.sub_le _ _)
 have size:d.natDegree≤(a.natDegree+b.natDegree+2)*H:=by
  have p:=pa a.natDegree;have q:=pb b.natDegree
  rw[coeff_natDegree] at p q
  have u:=natDegree_mul_le (p:=a.leadingCoeff) (q:=b.leadingCoeff)
  unfold d;rw[add_mul,add_mul]
  exact natDegree_mul_le.trans (by omega)
 refine ⟨d.roots.toFinset,(Multiset.toFinset_card_le _).trans ((card_roots' _).trans size),?_⟩
 intro z hz
 have ne:d.eval z≠0:=fun zz => hz (Multiset.mem_toFinset.mpr ((mem_roots dn).mpr zz))
 simp only[d,eval_mul,mul_ne_zero_iff] at ne
 let j:=evalRingHom z
 have au:a.map j≠0:=leadingCoeff_ne_zero.mp (by rw[leadingCoeff_map_of_leadingCoeff_ne_zero j ne.1.1];exact ne.1.1)
 have ad:=(natDegree_map_of_leadingCoeff_ne_zero j (p:=a) ne.1.1)
 have bd:=(natDegree_map_of_leadingCoeff_ne_zero j (p:=b) ne.1.2)
 refine ⟨au,ad,?_⟩
 by_contra no
 apply ne.2
 change j (resultant a b a.natDegree b.natDegree)=0
 rw[←resultant_map_map,←ad,←bd]
 exact resultant_eq_zero_iff.mpr ⟨Or.inl au,no⟩
theorem split_rel {a b:B} (an:a≠0):∃g u v:B,g≠0 ∧ a=g*u∧b=g*v∧Rel u v:=by
 have inj:=IsFractionRing.injective K[X] (RatFunc K)
 let c:=EuclideanDomain.gcd (a.map ι) (b.map ι)
 have cn:c≠0:=fun z=>(Polynomial.map_ne_zero_iff inj).mpr an (EuclideanDomain.gcd_eq_zero_iff.mp z).1
 obtain ⟨g,gp,gn,gd,ga⟩:=u4M c cn
 obtain ⟨u,au⟩:=gp.dvd_of_fraction_map_dvd_fraction_map (ga.dvd.trans (EuclideanDomain.gcd_dvd_left _ _))
 obtain ⟨v,bv⟩:=gp.dvd_of_fraction_map_dvd_fraction_map (ga.dvd.trans (EuclideanDomain.gcd_dvd_right _ _))
 refine ⟨g,u,v,gn,au,bv,?_⟩
 intro t tu tv
 have dh:g.map ι*t∣c:=by
  apply EuclideanDomain.dvd_gcd
  ·rw[au,Polynomial.map_mul];exact mul_dvd_mul_left _ tu
  ·rw[bv,Polynomial.map_mul];exact mul_dvd_mul_left _ tv
 obtain ⟨w,e⟩:=dh.trans ga.symm.dvd
 have gn':g.map ι≠0:=(Polynomial.map_ne_zero_iff inj).mpr gn
 apply isUnit_iff_exists_inv.mpr
 refine ⟨w,mul_left_cancel₀ gn' ?_⟩
 rw[←mul_assoc,mul_one];exact e.symm
theorem pair {a b:B} {H:ℕ} (an:a≠0) (pa:peak a H) (pb:peak b H):
 ∃ (g:B) (E:Finset K),g≠0 ∧ g∣a ∧ g∣b ∧ E.card≤(a.natDegree+b.natDegree+2)*H ∧
 ∀ z∉E,∀ (l:A→+*AlgebraicClosure K),
   l (atSeed a z)=0→l (atSeed b z)=0→l (atSeed g z)=0:=by
 by_cases bn:b=0
 ·refine ⟨a,∅,an,dvd_refl _,bn.symm ▸ dvd_zero _,by simp,?_⟩
  exact fun _ _ _ e _=>e
 obtain ⟨g,u,v,gn,e,d,c⟩:=split_rel (b:=b) an
 have du:u∣a:=e.symm ▸ dvd_mul_left _ _
 have dv:v∣b:=d.symm ▸ dvd_mul_left _ _
 have un:u≠0:=right_ne_zero_of_mul (e ▸ an)
 have vn:v≠0:=right_ne_zero_of_mul (d ▸ bn)
 obtain ⟨E,ec,cp⟩:=rel_good un vn (pa.dvd an du) (pb.dvd bn dv) c
 refine ⟨g,E,gn,⟨u,e⟩,⟨v,d⟩,ec.trans (Nat.mul_le_mul_right _ ?_),?_⟩
 ·have:=natDegree_le_of_dvd du an;have:=natDegree_le_of_dvd dv bn;omega
 intro z hz l r t
 by_contra bad
 unfold atSeed at r t bad
 rw[e,Polynomial.map_mul,map_mul] at r
 rw[d,Polynomial.map_mul,map_mul] at t
 have q:=(cp z hz).2.2.map l
 unfold atSeed at q
 rw[(mul_eq_zero.mp r).resolve_left bad,(mul_eq_zero.mp t).resolve_left bad] at q
 exact not_isCoprime_zero_zero q

theorem leave {g d:B} (gn:g≠0) :
 ∃ h:B,h≠0∧h∣g∧Rel h d∧∀ z:K,∀ l:A→+*AlgebraicClosure K,
  l (atSeed d z)≠0→l (atSeed g z)=0→l (atSeed h z)=0:=by
 induction g using (measure (fun p:B=>p.natDegree)).wf.induction with
 | _ g ih=>
  by_cases cp:Rel g d
  ·exact ⟨g,gn,dvd_refl _,cp,fun _ _ _ e=>e⟩
  unfold Rel IsRelPrime at cp
  push Not at cp
  obtain ⟨t,tg,td,non⟩:=cp
  have tn:t≠0:=by
   rintro rfl
   exact (Polynomial.map_ne_zero_iff (IsFractionRing.injective K[X] (RatFunc K))).mpr gn (zero_dvd_iff.mp tg)
  have tp:0<t.natDegree:=by
   by_contra! bad;apply non
   rw[Polynomial.isUnit_iff_degree_eq_zero,degree_eq_natDegree tn,show t.natDegree=0 by omega];rfl
  obtain ⟨u,up,un,ud,ua⟩:=u4M t tn
  obtain ⟨v,e⟩:=up.dvd_of_fraction_map_dvd_fraction_map (ua.dvd.trans tg)
  obtain ⟨w,o⟩:=up.dvd_of_fraction_map_dvd_fraction_map (ua.dvd.trans td)
  have vn:v≠0:=right_ne_zero_of_mul (e ▸ gn)
  have lt:v.natDegree<g.natDegree:=by rw[e,natDegree_mul un vn];omega
  obtain ⟨h,hn,dv,rel,safe⟩:=ih v lt vn
  refine ⟨h,hn,dv.trans (e.symm ▸ dvd_mul_left _ _),rel,?_⟩
  intro z l hz he
  refine safe z l hz ?_
  unfold atSeed at *
  rw[o,Polynomial.map_mul,map_mul] at hz
  rw[e,Polynomial.map_mul,map_mul] at he
  exact (mul_eq_zero.mp he).resolve_left (left_ne_zero_of_mul hz)
end
end ProximityPrize.SubmissionBinaryLower.uiU
end
section
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
namespace ProximityPrize.SubmissionBinaryLower.uiU
open Polynomial ubi uck ucK
open scoped BigOperators Classical
noncomputable section
variable {K:Type} [Field K] [CharP K 2]
local notation "A" => Polynomial K
local notation "B" => Polynomial (Polynomial K)
local notation "P" => ContactPoly (Polynomial K)
local notation (priority:=high) "X" => Polynomial.X
open udR
theorem shape {f:P} (sl:f.natDegree=1) (iv:contactDeriv f=0):
 derivative (cf f 1 4)=head f ∧ cf f 1 1=0 ∧ cf f 1 3=0:=by
 have e:=uhv f 1
 rw[iv,coeff_zero,if_neg (by decide)] at e
 have a:=congrArg (fun p:Polynomial B=>p.coeff 4) e
 change (0:Polynomial B).coeff 4=(_+_:Polynomial B).coeff 4 at a
 rw[coeff_zero,coeff_add,coeff_dXBi,coeff_derivative] at a
 have e2:=uhv f 2
 rw[iv,coeff_zero,if_neg (by decide),coeff_eq_zero_of_natDegree_lt (by omega: f.natDegree<2)] at e2
 have t (i:ℕ):(f.coeff 1).coeff (i+1)*(i+1:B)=0:=by
  have u:=congrArg (fun p:Polynomial B=>p.coeff i) e2.symm
  change (_+_:Polynomial B).coeff i=(0:Polynomial B).coeff i at u
  simpa only [coeff_add,coeff_dXBi,coeff_zero,map_zero,zero_add,show 2-1=1 by rfl,coeff_derivative] using u
 have two:(2:B)=0:=CharTwo.two_eq_zero
 have four:(4:B)=0:=by linear_combination 2*two
 refine ⟨?_,?_,?_⟩
 ·rw[show ((4:ℕ):B)=0 by simpa using four,zero_add,mul_one] at a
  change derivative ((f.coeff 1).coeff 4)=(f.coeff 0).coeff (4+1)
  have u:=eq_neg_of_add_eq_zero_left a.symm
  simpa [CharTwo.neg_eq] using u
 ·simpa [cf] using t 0
 ·simpa [cf,two] using t 2

theorem degree {f:P} (fw:wdeg 1048575 f≤5664000)
 (i:ℕ) (hi:i≤4) (quartic:(f.coeff 1).natDegree=4):
 (cf f 1 i).natDegree+i*1048575+1048574≤5664000:=by
 by_cases ne:cf f 1 i=0
 ·rw[ne,natDegree_zero];omega
 exact (ug4 _ _ _).mp fw 1 i (cf f 1 i).natDegree (by change (cf f 1 i).coeff _≠0;rw[coeff_natDegree];exact leadingCoeff_ne_zero.mpr ne)

variable {I:Type} [Fintype I]
def nodes (x:I→K):A:=∏i:I,(X-C (x i))
def Caught (x:I→K) (f:P) (h:B) (z:K):Prop:=
 ∀ l:A→+*AlgebraicClosure K,l (nodes x)≠0 → l (atSeed (head f) z)≠0 →
 l (atSeed (cf f 1 4) z)=0→l (atSeed (cf f 1 2) z)=0→l (atSeed (cf f 1 0) z)=0→l (atSeed h z)=0
theorem grid_peak (x:I→K):peak ((nodes x).map C) 0:=by
 intro i;rw[coeff_map,natDegree_C]
theorem peak.prod {a b:B} {H:ℕ} (pa:peak a H) (pb:peak b 0) (an:a≠0) (bn:b≠0):peak (a*b) H:=by
 have u:seedDegree a≤H:=(uur ..).mpr pa
 have v:seedDegree b≤0:=(uur ..).mpr pb
 apply (uur ..).mp
 rw[uAWx an bn];omega

theorem stable {f:P} {q:ℕ} (x:I→K) (sz:Fintype.card I=2097152)
 (fn:f≠0) (sl:f.natDegree=1) (iv:contactDeriv f=0) (qu:(f.coeff 1).natDegree=4)
 (fw:wdeg 1048575 f≤5664000) (ht:mixed q f≤42*q):
 ∃ (h:B) (E:Finset K),Gate f h (mixed q f) ∧ h.natDegree≤421126 ∧
   E.card≤470000000*q ∧ ∀z∉E,Clear x f h z ∧ Caught x f h z:=by
 by_cases tn:head f=0
 ·refine ⟨1,∅,⟨one_ne_zero,?_,fun _=>one_dvd _,Or.inl rfl⟩,by simp,by simp,?_⟩
  ·intro i;simp [coeff_one];split<;>simp
  intro z hz
  refine ⟨⟨by simp[atSeed],by simp[atSeed],by simp[atSeed,isCoprime_one_left],fun i=>by simp[atSeed,isCoprime_one_left]⟩,?_⟩
  intro l _ hl;simp [tn,atSeed] at hl
 let a:=cf f 1 4
 let b:=cf f 1 2
 let c:=cf f 1 0
 let d:=head f*((nodes x).map C)
 have pc (r y:ℕ):peak (cf f r y) (mixed q f):=by
  intro i
  by_cases hn:(cf f r y).coeff i=0
  ·simp[hn]
  exact (Nat.le_add_right _ _).trans ((ujW q _ f).mp le_rfl r y i hn)
 have an:a≠0:=by
  unfold a cf
  rw[←qu,coeff_natDegree]
  apply leadingCoeff_ne_zero.mpr
  rw[←sl,coeff_natDegree];exact leadingCoeff_ne_zero.mpr fn
 have ad:a.natDegree≤421126:=by have u:=degree fw 4 (by decide) qu;unfold a;omega
 have bd:b.natDegree≤2518276:=by have u:=degree fw 2 (by decide) qu;unfold b;omega
 have cd:c.natDegree≤4615426:=by have u:=degree fw 0 (by decide) qu;unfold c;omega
 have sh:=shape sl iv
 have hd:(head f).natDegree≤421126:=by
  rw[←sh.1];exact (natDegree_derivative_le a).trans ((Nat.sub_le ..).trans ad)
 have xn:nodes x≠0:=Finset.prod_ne_zero_iff.mpr fun i _=>X_sub_C_ne_zero _
 have xd:(nodes x).natDegree=2097152:=by
  unfold nodes;rw[natDegree_prod _ _ (fun i _=>X_sub_C_ne_zero (x i))];simp[sz]
 have mn:(nodes x).map C≠(0:B):=(Polynomial.map_ne_zero_iff C_injective).mpr xn
 have dn:d≠0:=mul_ne_zero tn mn
 have dd:d.natDegree≤2518278:=by
  refine natDegree_mul_le.trans ?_
  have l:((nodes x).map C:B).natDegree≤(nodes x).natDegree:=natDegree_map_le
  omega
 have pd:peak d (mixed q f):=(pc 0 5).prod (grid_peak x) tn mn
 obtain ⟨j,E,jn,ja,jb,ec,je⟩:=pair (b:=b) an (pc 1 4) (pc 1 2)
 have pj:peak j (mixed q f):=(pc 1 4).dvd an ja
 obtain ⟨g,F,gn,gj,gc,fc,ge⟩:=pair (b:=c) jn pj (pc 1 0)
 obtain ⟨h,hn,hg,cp,he⟩:=leave (d:=d) gn
 have ha:=hg.trans (gj.trans ja)
 have ph:peak h (mixed q f):=(pc 1 4).dvd an ha
 have de:= (natDegree_le_of_dvd ha an).trans ad
 obtain ⟨G,uc,u⟩:=rel_good hn dn ph pd cp
 refine ⟨h,E∪(F∪G),⟨hn,ph,?_,Or.inr tn⟩,de,?_,?_⟩
 ·intro y
  by_cases e:4<y
  ·unfold cf;rw[coeff_eq_zero_of_natDegree_lt (qu.trans_lt e)];exact dvd_zero _
  interval_cases y
  ·exact hg.trans gc
  ·rw[sh.2.1];exact dvd_zero _
  ·exact hg.trans (gj.trans jb)
  ·rw[sh.2.2];exact dvd_zero _
  exact ha
 ·have jd:=(natDegree_le_of_dvd ja an).trans ad
  have v:=Nat.mul_le_mul_right (mixed q f) (Nat.add_le_add_left (Nat.add_le_add ad bd) 2)
  have v':=Nat.mul_le_mul_right (mixed q f) (Nat.add_le_add_left (Nat.add_le_add jd cd) 2)
  have v'':=Nat.mul_le_mul_right (mixed q f) (Nat.add_le_add_left (Nat.add_le_add de dd) 2)
  have s1:=Finset.card_union_le E (F∪G);have s2:=Finset.card_union_le F G
  rw[add_comm _ 2] at ec fc uc
  omega
 intro z hz
 simp only[Finset.mem_union,not_or] at hz
 obtain ⟨n,r,s⟩:=u z hz.2.2
 have eq:atSeed d z=atSeed (head f) z*nodes x:=by
  unfold d atSeed
  rw[Polynomial.map_mul,Polynomial.map_map]
  have p:(evalRingHom z).comp (C:K→+*A)=RingHom.id K:=by ext;simp
  rw[p,Polynomial.map_id]
 rw[eq] at s
 refine ⟨⟨n,r,s.of_mul_right_left,?_⟩,?_⟩
 ·intro i
  have di:X-C (x i)∣nodes x:=Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  obtain ⟨t,dt⟩:=di;have cp:=s.of_mul_right_right;rw[dt] at cp;exact cp.of_mul_right_left
 intro l lo hl ra rb rc
 apply he z l
 ·rw[eq,map_mul];exact mul_ne_zero hl lo
 exact ge z hz.2.1 l (je z hz.1 l ra rb) rc
end
end ProximityPrize.SubmissionBinaryLower.uiU
end
end
