import ProximityPrize.SubmissionBinaryLower.Deep80
import ProximityPrize.SubmissionBinaryLower.BPRowsOneFb879
import ProximityPrize.SubmissionBinaryLower.BPSplice78
import ProximityPrize.SubmissionBinaryLower.BPSplitDeep78
import ProximityPrize.SubmissionBinaryLower.BPRowsB378b
import ProximityPrize.SubmissionBinaryLower.BPRowsB378
import ProximityPrize.SubmissionBinaryLower.BetaReceiptEarlyOther76
import ProximityPrize.SubmissionBinaryLower.BetaPlans76x3
import ProximityPrize.SubmissionBinaryLower.BetaReceiptEarlyZero76
import ProximityPrize.SubmissionBinaryLower.CrossPrelude76

set_option Elab.async false
set_option linter.all false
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
open ucb ucg udD udj ucZ Fa ucK Ef MX
noncomputable def nodal81 (D:kA):Finset I:=
 (ujU D).filter fun i=>
  (D.f0.map (evalRingHom (BinaryIRSProfile.domain i))).coeff 5=0 /\
  (D.f0.map (evalRingHom (BinaryIRSProfile.domain i))).coeff 4=0
theorem transfer81{u₀ u₁:I->Fld}{q:ℕ}{f:Model u₀ u₁ q}{x:Fld}{P:Fld[X]}{Az:Finset I}
 (d:Hz f x P Az)(uncapped:(uhD f).card<45000):
 (nodal81 d.D).card<=(aaK.clearTail f).card:=by
 have full:uhD f=umK f:=by
  apply Finset.eq_of_subset_of_card_le u2y
  rw[u2x] at uncapped ⊢
  omega
 apply Finset.card_le_card
 intro i hi
 obtain⟨hs,t,b⟩:=Finset.mem_filter.mp hi
 rw[urY] at hs
 obtain⟨two,ex⟩:=(Finset.mem_filter.mp hs).2
 have h5:=(d.oddStable i 5 (Or.inr rfl)).mp t
 have m:i∈PB f:=ukj.mpr ⟨by rwa[←d.orders],(d.slopeFibre i).mp ex,Or.inr h5⟩
 rw[aaK.clearTail,uiB,full]
 exact Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨Finset.mem_union_left _ m,m⟩,h5,(d.oddStable4 i).mp b⟩

def deep81 (t n₀ n₁ n₃ tau E M:ℤ):Prop:=
 2621461261484+2658191*tau+8733146*n₃<=10000003*t+14461162*n₀+7100569*n₁+62183*E+1499517*M
def mix81:KP:=⟨454457,6356906,7441,-799265,-6364335,8197054,0⟩
private theorem hZf(D:kA)(x:Fld):
  (D.f0.map (evalRingHom x)).coeff 3=(D.gj 1).derivative.eval x /\
  (D.f0.map (evalRingHom x)).coeff 5=(D.gj 2).derivative.eval x:=by
 have b:D.f0.coeff 3=(D.Bj 1).comp (Polynomial.X^2):=D.uqE 1
 have a:D.f0.coeff 5=(D.Bj 2).comp (Polynomial.X^2):=D.uqE 2
 rw[coeff_map,coeff_map,ulj,ulj,b,a]
 exact⟨rfl,rfl⟩
private theorem iah(v:Fld[X])(x:Fld)(n:v≠0)(h:2<=v.rootMultiplicity x):
  v.eval x=0/\v.derivative.eval x=0:=by
 refine⟨(rootMultiplicity_pos n).mp (by omega),?_⟩
 by_cases z:v.derivative=0
 ·rw[z,eval_zero]
 have r:=rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero v x z
 exact(rootMultiplicity_pos z).mp (by omega)
private theorem nxh {k j:ℕ}{a H ρ τ y t φ i m μ:ℤ}
 (lev:2<=j)(s0:Site k 5 a H ρ τ y t φ i m)(div:(2:ℤ)∣τ)
 (info:aa8 j a ρ τ y t φ)(mn:0<=μ)
 (hp:k=2->a=3->H=0->τ=6->ρ=2->1<=μ):
 bxRdeep81.den*(a%2)+bxRdeep81.Qi k a<=
 mix81.eval (8*a+20*ρ-8*τ) H a y τ (Ce 2 τ) φ + bxRdeep81.node k+
 (bxRdeep81.i*i+bxRdeep81.m*μ):=by
 have s:Site k 5 a H ρ τ y t φ i μ:=
  ⟨s0.kind,s0.ha,s0.ht,s0.intt,s0.nn,mn,s0.one,s0.two,s0.node,s0.low,s0.mid,s0.z,s0.o,s0.d,
   s0.tri,s0.out,s0.extra,s0.fl,by omega,s0.lI,s0.deep,by omega,s0.ext62,s0.fresh,s0.fresh1,
   s0.boost63,s0.node63,s0.outsideFour64,s0.aoP,s0.noFour79⟩
 have cap:=s.kind
 interval_cases k
 ·have v:=bxSdeep81k0 s div info lev
  norm_num [bxRdeep81,mix81,tK.Qi,tK.node,KP.eval] at v ⊢
  linarith only[v]
 ·have v:=bxSdeep81k1 s div info lev
  norm_num [bxRdeep81,mix81,tK.Qi,tK.node,KP.eval] at v ⊢
  linarith only[v]
 ·have v:=bxSdeep81k2 s div info lev (hp rfl)
  by_cases ap:(1:ℤ)<=a<;>norm_num [bxRdeep81,mix81,tK.Qi,tK.node,KP.eval,ap] at v ⊢<;>linarith only[v]
 ·have v:=bxSdeep81k3 s div info lev
  norm_num [bxRdeep81,mix81,tK.Qi,tK.node,KP.eval] at v ⊢
  linarith only[v]
 ·have v:=bxSdeep81k4 s div info lev
  norm_num [bxRdeep81,mix81,tK.Qi,tK.node,KP.eval] at v ⊢
  linarith only[v]
private theorem mark81 (F:aqF data)(D₁:Lab data g)
 (c:g^4=jF.coeff 1)(G:aJM D p q r){J J₄:Finset I}
 (M:bBa F J J₄)(lev:2<=D₁.j)(i:I)
 (k:D.k i=2)(a:ajn D (uh4 i)=3)(h:aOT D (uh4 i)=0)
 (τ:agn data (uh4 i)=6)(rh:axB data (uh4 i)=2):1<=HO (nodal81 D) i:=by
 have s:=aGj F D₁ c G M i
 unfold sample at s
 have y:=(s.node (M.cap i)).trans (if_pos (by omega:0<agn data (uh4 i)))
 have t:=s.intt
 have ready0:=ready (d:=data) c G.qNonzero (uh4 i) (by omega) (by rw[cTT,(dsn i).2,Nat.cast_one,y])
 unfold tt at t
 have tst:=ready0 4 (by unfold tt;omega) (by decide) (by omega) (by omega)
   (by unfold zz;omega) (by omega) (by omega)
 have mid:=u0 (S:=S) i (tst.cY6 (D₁.sz lev) (by unfold tt;omega))
 rw[b93] at a
 unfold byG at a
 have ha:2<=(D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i):=by omega
 obtain⟨u,w⟩:=iah _ _ D.GV ha
 have top:=(hZf D (BinaryIRSProfile.domain i)).2.trans w
 have hit:i∈nodal81 D:=Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,k,u⟩,top,mid⟩
 simp[HO,hit]
theorem deepPrice81(F:aqF data)(D₁:Lab data g)
 (c:g^4=jF.coeff 1)(G:aJM D p q r){J J₄:Finset I}
 (M:bBa F J J₄)(p0:S.P0=0)(m21:S.M21≠0)(one:F.j=1)(lev:2<=D₁.j):
 deep81 (aEP D) D.n0 D.n1 D.n3 (denominator (D.gj 2)).natDegree (ujU D).card (nodal81 D).card:=by
 have ord:(F.order:ℤ)=2:=by rw[aqF.order,one];rfl
 have ll:level F D₁=5:=by simp[level,one]
 obtain⟨hsa,hsr,hsτ,hsy,hso⟩:=b90 data
 let s:=uoo data
 let b:=mix81
 let w:=bxRdeep81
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
   cost (uh4 i)+w.node (D.k i)+(w.i*HO J i+w.m*HO (nodal81 D) i):=
  by
   have site:=aGj F D₁ c G M i
   unfold sample at site
   rw[ll] at site
   have hy:=site.node (M.cap i)
   have inf:=cVg F D₁ c G.qNonzero (uh4 i) (by
    intro ht
    rw[cTT,(dsn i).2,Nat.cast_one]
    exact(hy.trans (if_pos ht)).symm)
   have dv:=F.u45 (uh4 i)
   rw[ord] at dv
   unfold cost
   rw[ord]
   exact nxh lev site dv inf (by unfold HO;split<;>omega) (mark81 F D₁ c G M lev i)
 have hext (x:L)(hx:x∈ext):w.den*(ajn D x%2)<=cost x:=by
  have hout:aG5 x:=fun i hi=>
   (Finset.mem_sdiff.mp hx).2 (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,hi⟩)
  have site:=outside F D₁ c G x hout
  unfold sample at site
  rw[ll] at site
  have dv:=F.u45 x
  rw[ord] at dv
  have h:=nxh (μ:=0) lev site dv (cVg F D₁ c G.qNonzero x (by
   intro ht
   rw[po,Polynomial.rootMultiplicity_eq_zero (u0m x hout),Nat.cast_zero]
   exact((site.out rfl).2.1 ht).symm)) le_rfl (by omega)
  simpa [tK.Qi,tK.node,cost,ord,w,b] using h
 have hn:=Finset.sum_le_sum (s:=(Finset.univ:Finset I)) (fun i _=>hnode i)
 have hx:=Finset.sum_le_sum (s:=ext) hext
 have hp:(∑ i:I,(w.i*HO J i+w.m*HO (nodal81 D) i))=w.i*J.card+w.m*(nodal81 D).card:=by
  rw[Finset.sum_add_distrib,<-Finset.mul_sum,<-Finset.mul_sum,bdj,bdj]
 have all:
    (∑ x∈s,w.den*(ajn D x%2))+w.e*(ujU D).card<=
    (∑ x∈s,cost x)+(w.z*D.n0+w.o*D.n1-w.v*D.n3)+(w.i*J.card+w.m*(nodal81 D).card):=by
  rw[<-hs_union,Finset.sum_union hdisj,Finset.sum_union hdisj,Finset.sum_map,Finset.sum_map]
  rw[Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
   hp,cvW,cuP D M.cap] at hn
  linarith only[hn,hx]
 unfold s at all
 rw[<-Finset.mul_sum,hso] at all
 simp only[cost,KP.eval,Finset.sum_add_distrib,Finset.sum_sub_distrib,<-Finset.mul_sum] at all
 rw[hsa,hsr,hsτ] at all
 have hm:=uAiR data G M.cap
 obtain⟨hu,ha⟩:=dr9 data G p0 m21
 have hc:=jdH F s
 have he:=data.degree_source
 have he':8*(data.e.natDegree:ℤ)<=(data.source.natDegree:ℤ):=by omega
 unfold deep81
 simp only [w,b,mix81,bxRdeep81] at all
 simp only [zero_mul,add_zero,zero_add] at all
 unfold s at hc
 rw[hsy] at all
 linarith only [all,hm,hu,ha,hc,he']
end ProximityPrize.SubmissionBinaryLower.ufn.Nq
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower.ufn.bNF
open ubl (wY N)
open Og (aax)
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ucb ubx Fa Fe.Gl
open ucZ
open LG
open BE (jS)
open KW (qJ)
open scoped BigOperators
set_option maxRecDepth 6500
set_option maxHeartbeats 1950000
private theorem mGw:
  oN 1048575 2258 4504 2259 =
   ![2552670,3842619240,0,4029272548273380,6824580378638037375,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private theorem mGF:
  oN 1048575 2258 4504 4505 =
   ![7625261,20995586268,0,22015439223971108,69880782939517903440,0,0,0]:=by
 apply Iq 1048575 2258 4504 2259 1123 0 2258 0 2259 0 0 (by decide) _ _ mGw
 ·intro j hj
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem mGG:
  oN 1048575 2258 4504 6763 =
   ![10174543,34397587375,1920034979,36068438697224086,144516916363653291130,11341423796603974778,10816038001997,2168200456581]:=by
 apply Iq 1048575 2258 4504 4505 1129 1 2257 2 2257 2 (-2) (by decide) _ _ mGF
 ·intro j hj
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
theorem Vi:
  oN 1048575 2258 4504 6763 =
   ![10174543,34397587375,1920034979,36068438697224086,144516916363653291130,11341423796603974778,10816038001997,2168200456581]:=
 mGG
private theorem lqn:
  oN 1048575 2257 4500 2258 =
   ![2550411,3837518418,0,4023923956395141,6812503258176973713,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private theorem lqt:
  oN 1048575 2257 4500 4500 =
   ![7611726,20937171706,0,21954187192430812,69612967602938819488,0,0,0]:=by
 apply Iq 1048575 2257 4500 2258 1121 0 2257 0 2258 0 0 (by decide) _ _ lqn
 ·intro j hj
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem lqu:
  oN 1048575 2257 4500 4501 =
   ![7613983,20947328206,0,21964837041872416,69660891925426037488,0,0,0]:=by
 rw[show (4501:ℕ)=4500+1 by decide,Xp,lqt]
 decide+kernel
private theorem lqv:
  oN 1048575 2257 4500 6757 =
   ![10161007,34326419646,1917483440,35993814016148304,144108589979552758484,11317301669885224996,10793033321856,2164357841856]:=by
 apply Iq 1048575 2257 4500 4501 1128 1 2257 2 2255 2 (-2) (by decide) _ _ lqu
 ·intro j hj
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem lqw:
  oN 1048575 2257 4500 6758 =
   ![10161008,34326426403,1917485697,35993821101367322,144108637854377663110,11317317661224548622,10793048572405,2164362935905]:=by
 rw[show (6758:ℕ)=6757+1 by decide,Xp,lqv]
 decide+kernel
theorem VA:
  oN 1048575 2257 4500 6758 =
   ![10161008,34326426403,1917485697,35993821101367322,144108637854377663110,11317317661224548622,10793048572405,2164362935905]:=
 lqw
open Fe.Gl Og
abbrev base:ℕ:=1410
abbrev ai1:ℕ:=2258
abbrev ae2:ℕ:=1002
abbrev ajA:ℕ:=842
abbrev agw:ℕ:=120
abbrev aZk:ℕ:=4504
abbrev byH:ℕ:=13536
abbrev aQY:ℕ:=14794823267
abbrev aQ7:ℕ:=204987999
abbrev ad0(q:ℕ):=904064643*q
abbrev azc(q:ℕ):=904159479*q
abbrev axv(q:ℕ):=5939900000000000000*q
def usQ(q:ℕ):aax:=
 ⟨true,637,11407900475,83,182,427664,6552574312,(if q=1 then 17958377635 else 32641544908),0,0⟩
theorem uzE(q:ℕ)(hq:q=1\/q=2):
  uhe.ail base byH aQY aQ7 q (azc q)
   (axv q) (usQ q)=true:=by
 rcases hq with rfl | rfl<;>decide+kernel
theorem uyx(q H:ℕ)(height:H<=42*q):
  ad0 q+ai1*H<=azc q:=by
 simp only[ad0,ai1,azc]
 omega
def acP(nReg nThree nFinite:ℕ):ℕ:=
 2*(base*GJ+(ae2*nReg+ajA*nThree)+agw*nFinite)-1
theorem ufw{W WF nReg nThree nFinite:ℕ}
  (wf:WF<=5677590)(three:nFinite<=45000)(hv:nThree<=99880)
  (raw:W+2*ae2*nReg<=acP nReg nThree nFinite+ai1*(WF-1048574)):
  W<=aQY:=by
 have k2Q:=raw.trans (Nat.add_le_add_left
  (Nat.mul_le_mul_left ai1 (Nat.sub_le_sub_right wf 1048574))
  (acP nReg nThree nFinite))
 have pos:1<=2*(base*GJ+(ae2*nReg+ajA*nThree)+agw*nFinite):=
  (by decide:1<=2*(base*GJ)).trans
   (Nat.mul_le_mul_left _ ((Nat.le_add_right ..).trans (Nat.le_add_right ..)))
 unfold acP at k2Q
 zify [pos] at k2Q three hv ⊢
 norm_num[base,GJ,ae2,ajA,agw,ai1,aQY] at k2Q ⊢
 omega
theorem ufv(W WF nReg nThree nFinite fits fitFinite:ℕ)
  (G lineSum charge:ℤ)
  (raw:W+2*ae2*nReg<=acP nReg nThree nFinite+ai1*(WF-1048574))
  (full:nFinite<=fitFinite+45000)(wf:1048574<=WF)
  (gap:G<86001)(rootGap:G=(WF:ℤ)-1048574-charge)
  (order:(2*base:ℤ)*fits+2*ajA*nThree+2*agw*fitFinite+ai1*charge<=lineSum):
  (W:ℤ)-lineSum+2*base*(fits-(GJ:ℤ))<=aQ7:=by
 have sp:1<=2*(base*GJ+(ae2*nReg+ajA*nThree)+agw*nFinite):=by
  simp only[base,GJ,ae2,ajA,agw]
  omega
 unfold acP at raw
 zify [sp,wf] at raw
 simp only[base,GJ,ajA,agw,ai1,aQ7] at raw order ⊢
 omega
open uld (avd co7)
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY)
open ubi ubw ucq ucZ
open ucz uck uf8 ucK
open LA Sc
open ucb BE sY
open MX
open udj (regular three)
open ueK (exceptional)
open ubx (linePow)
open udD (G_val)
open ucg (count)
open Ef (tM)
open KW (TB)
open Sf Fa
open scoped Classical
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority:=high) "X" => Polynomial.X
noncomputable def primary {u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)(i:I)(marks:Bool:=true):=
 base+(if i∈regular f then ae2 else 0)+(if i∈three f then ajA else 0) +
  (if i∈uhD f then agw else 0)
noncomputable def abw {u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)(i:I)(marks:Bool:=true):=
 (if i∈regular f then ae2 else 0)+(if i∈uhD f then agw else 0)
noncomputable def W {u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)(marks:Bool:=true):ℕ:=
 acP (regular f).card (three f).card (uhD f).card
private theorem uxb{J:Type} [Fintype J] [DecidableEq J]
  (R F B A M:Finset J)(all:B⊆A)(full: ∀ i,i ∉ A->(i∈F↔i∈M))(many:GJ<=A.card):
  acP R.card B.card F.card <
   ∑ i,if i∈A then 2*(base+(if i∈R then ae2 else 0) +
     (if i∈B then ajA else 0)+(if i∈F then agw else 0))
    else 2*((if i∈R then ae2 else 0)+(if i∈M then agw else 0)):=by
 have h (i:J):
   (if i∈A then 2*(base+(if i∈R then ae2 else 0) +
     (if i∈B then ajA else 0)+(if i∈F then agw else 0))
    else 2*((if i∈R then ae2 else 0)+(if i∈M then agw else 0))) =
   ((if i∈A then 2*base else 0)+(if i∈R then 2*ae2 else 0) +
    (if i∈B then 2*ajA else 0)+(if i∈F then 2*agw else 0)):=by
  by_cases hi:i∈A
  ·simp only[ite_eq_left hi];split_ifs<;>rfl
  ·have nb:i ∉ B:=fun h=>hi (all h)
   have nf:=full i hi
   simp only[ite_eq_right hi,ite_eq_right nb,nf,zero_add,add_zero]
   split_ifs<;>rfl
 simp only[h,Finset.sum_add_distrib,<- Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,
  Finset.sum_const,smul_eq_mul,acP,base,GJ,ae2,ajA,agw]
 dsimp only[GJ] at many
 omega
theorem a5z{u₀ u₁:I->K}{q:ℕ}{marks:Bool}{f:Model u₀ u₁ q}
  {z:K}{P:K[X]}{Az:Finset I}(d:Hz f z P Az)(many:GJ<=Az.card):
  W f marks < ∑ i,if i∈Az then 2*primary f i marks else 2*abw f i marks:=
 uxb (regular f) (uhD f) (three f) Az (uhD f) (upI d)
  (fun _ _=>Iff.rfl) many
theorem aHh(k r t b l:ℕ)(hk:k<=3)
  (eq:UL (1410+r+t+b) k ai1<=l+2*r):
  (2*1410:ℤ)+2*t+2*b+ai1*(2*(k:ℤ)-1)<=l:=by
 interval_cases k<;>simp[UL,ai1] at eq ⊢<;>omega
theorem bGd{u₀ u₁:I->K}{q:ℕ}{marks:Bool}{f:Model u₀ u₁ q}
  {Az:Finset I}(forced:three f⊆Az)(cap: ∀ i,f.k i<=3)
  (L:I→ℕ)(low: ∀ i,UL (primary f i marks) (f.k i) ai1 <=
   L i+(if i∈regular f then 2*ae2 else 0)):
  (2*base:ℤ)*Az.card+2*ajA*(three f).card +
   2*agw*(Az∩uhD f).card+ai1*(∑ i∈Az,(2*(f.k i:ℤ)-1)) <=
   ∑ i∈Az,(L i:ℤ):=by
 have site (i:I):
   (2*base:ℤ)+(if i∈three f then (2*ajA:ℤ) else 0) +
    (if i∈uhD f then (2*agw:ℤ) else 0)+ai1*(2*(f.k i:ℤ)-1)<=L i:=by
  have h:=aHh (f.k i) (if i∈regular f then ae2 else 0)
   (if i∈three f then ajA else 0) (if i∈uhD f then agw else 0)
   (L i) (cap i) (by simpa only [primary,base,ai1,mul_ite,mul_zero] using low i)
  push_cast at h
  norm_num[base,ai1,ae2,ajA,agw,mul_ite,mul_zero] at h ⊢
  exact h
 have h:=Finset.sum_le_sum (s:=Az) (fun i _=>site i)
 rw[Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib] at h
 rw[<- Finset.sum_filter,<- Finset.sum_filter] at h
 rw[Finset.filter_mem_eq_inter,Finset.filter_mem_eq_inter,
  Finset.inter_eq_right.mpr forced,Finset.sum_const,Finset.sum_const,Finset.sum_const,
  <- Finset.mul_sum] at h
 simpa only [nsmul_eq_mul,mul_comm] using h
abbrev akX(n₁ n₂ n₄:ℕ):=Fin n₁ ⊕ Fin n₂ ⊕ Fin n₄
def ui7{n₁ n₂ n₄:ℕ}:akX n₁ n₂ n₄→ℕ:=Sum.elim (fun _=>3) (fun _=>1)
def aQ2{u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)(d:K[X][X])
  (s J T H:ℕ)(marks:Bool:=true):Prop:=
 (∑ i,Fintype.card (FC (primary f i marks) s q T)) +
  (regular f).card*Fintype.card (DG.acV 2412 s 1002 J (T+s*H)) +
  Fintype.card (ud2 (akX (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=>120)) +
  Fintype.card (SU wY (W f marks-f.WF) (s-1) q (T-mixed q f.F) (J-4) d.natDegree (TS d)) <
 Fintype.card (SU wY (W f marks) s q T J d.natDegree (TS d)) +
  (∑ i,Fintype.card (FC (primary f i marks-f.k i) (s-1) q (T-H))) +
  Fintype.card (ud7 (akX (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=>120) ui7)
def ajm{u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)(d:K[X][X])(marks:Bool:=true):Prop:=
 aQ2 f d ai1 aZk (ad0 q) (mixed q f.F) marks
private theorem enum{J:Type} [DecidableEq J](S:Finset J):
  ∃ reg:Fin S.card->J,(∀ r,reg r∈S)/\∀ i∈S,∃ r,reg r=i:=by
 let e:Fin S.card ≃ ↥S:=(Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
 refine⟨fun r=>(e r).val,fun r=>(e r).property, ?_⟩
 intro i hi
 exact⟨e.symm ⟨i,hi⟩,congrArg Subtype.val (e.apply_symm_apply ⟨i,hi⟩)⟩
private theorem ueH{u₀ u₁:I->K}{q:ℕ}{marks:Bool}(f:Model u₀ u₁ q)
  (i:I)(hit:i∈regular f):f.k i=2 /\
   GU (f.F.coeff 1) (BinaryIRSProfile.domain i)≠0/\primary f i marks=2412/\abw f i marks=1002:=by
 have h:=(Finset.mem_filter.mp hit).2
 have hn:i ∉ three f:=fun m=>(by decide:(2:ℕ)≠3)
  (h.1.symm.trans (Finset.mem_filter.mp m).2)
 have hs:i ∉ uhD f:=by
  intro hi
  rcases Finset.mem_union.mp (u2y hi) with ht | h₁
  ·exact h.2 (ukj.mp ht).2.1
  ·exact(by decide:(2:ℕ)≠1) (h.1.symm.trans (uir.mp h₁).1)
 exact⟨h.1,h.2,by simp[primary,base,ae2,hit,hn,hs],
  by simp[abw,ae2,hit,hs]⟩
private theorem uyf{u₀ u₁:I->K}{q:ℕ}{marks:Bool}(f:Model u₀ u₁ q)
  (i:I)(hit:i∈uhD f):abw f i marks=120:=by
 have ex:exceptional f i:=by
  rcases Finset.mem_union.mp (u2y hit) with ht | h₁
  ·exact(ukj.mp ht).2.1
  ·exact(uir.mp h₁).2.1
 have hr:i ∉ regular f:=fun m=>(Finset.mem_filter.mp m).2.2 ex
 simp[abw,hr,hit,agw]
private theorem uzc{R:Type} [Fintype R](m:R→ℕ)(s J T:ℕ)
  (h: ∀ i,m i=2412):
  (∑ i,Fintype.card (DG.acV (m i) s 1002 J T)) =
   Fintype.card R*Fintype.card (DG.acV 2412 s 1002 J T):=by
 simp only[h,Finset.sum_const,smul_eq_mul,Finset.card_univ]
private theorem uyg{u₀ u₁:I->K}{q H:ℕ}(f:Model u₀ u₁ q)
  (height:mixed q f.F<=H)(i:I)(hi:i∈aWN f):
  ∃ L:Nu K,L≠0/\Pl L 0 3 H /\
   (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) f.fc).coeff 0 =
    (X:Nu K)^1*L:=by
 have k:=(uir.mp hi).1
 obtain⟨L,n,b,e⟩:=cMd f height i hi
 rw[k] at e
 exact⟨L,n,b,e⟩
theorem uy5{u₀ u₁:I->K}{q:ℕ}{marks:Bool}(f:Model u₀ u₁ q)
  (d:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (s J T H:ℕ)(hs:1<=s)(hH:H<=T)(room:4<=J+s)
  (height:mixed q f.F<=H)(wf:wY-1<=f.WF)(fy8:aQ2 f d s J T H marks):
  ∃ (Q:BiPoly (Polynomial K))(E:Finset K),Q≠0/\Q.natDegree<=J+4*s /\
   E.card<=(regular f).card*H/\(∀ j a,((Q.coeff j).coeff a).natDegree<=T+s*H) /\
   tG Q wY+2*ae2*(regular f).card<=W f marks+s*(f.WF-(wY-1)) /\
   (∀ i,UL (primary f i marks) (f.k i) s<=Da Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) +
    (if i∈regular f then 2*ae2 else 0)) /\
   ∀ z ∉ E,∀ (P:K[X])(fits:Finset I),P.natDegree<=wY->evalContact (ubu f.F z) P=0 ->
    (∀ i,i∈fits↔P.eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z) ->
    W f marks<(∑ i,if i∈fits then 2*primary f i marks else 2*abw f i marks) ->
    BCHKSSubstitutionVanish.triEval Q z P=0:=by
 obtain⟨r,rmem,ronto⟩:=enum (regular f)
 obtain⟨e₁,mem₁,onto₁⟩:=enum (ukc f)
 obtain⟨e₄,mem₄,onto₄⟩:=enum (uh6 f)
 obtain⟨e₂,mem₂,onto₂⟩:=enum (uiB f)
 let e:akX (ukc f).card (uiB f).card (uh6 f).card->I:=Sum.elim e₁ (Sum.elim e₂ e₄)
 have tails (i:akX (ukc f).card (uiB f).card (uh6 f).card):
   ∃ r:ℕ,r<=5/\∃ L:Nu K,L≠0/\Pl L 0 (ui7 i) H /\
    (localized (BinaryIRSProfile.domain (e i)) (linePow u₀ u₁ q (e i)) f.fc).coeff 0 =
     (X:Nu K)^r*L:=by
  cases i with
  | inl a=>exact⟨1,by decide,uyg f height (e₁ a) (Finset.mem_inter.mp (Finset.mem_sdiff.mp (mem₁ a)).1).2⟩
  | inr t=>cases t with
   | inr c=>
    have hi:=(Finset.mem_inter.mp (mem₄ c)).2
    obtain⟨L,n,b,h⟩:=cpe f height (e₄ c) hi
    rw[(uir.mp (Finset.mem_filter.mp hi).1).1] at h
    exact⟨1,by decide,L,n,b,h⟩
   | inl b=>exact uxN f height (e₂ b) (Finset.mem_inter.mp (mem₂ b)).2
 choose er erle L Ln Lb Lf using tails
 have budget:
   (∑ i,Fintype.card (FC (primary f i marks) s q T)) +
    (∑ j,Fintype.card (DG.acV (primary f (r j) marks) s 1002 J (T+s*H))) +
    Fintype.card (ud2 (akX (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=>120)) +
    Fintype.card (SU wY (W f marks-wdeg wY f.F) (s-1) q (T-mixed q f.F) (J-4) d.natDegree (TS d)) <
   Fintype.card (SU wY (W f marks) s q T J d.natDegree (TS d)) +
    (∑ i,Fintype.card (FC (primary f i marks-f.k i) (s-1) q (T-H))) +
    Fintype.card (ud7 (akX (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=>120) ui7):=by
  rw[uzc _ s J _ (fun i=>(ueH (marks:=marks) f _ (rmem i)).2.2.1),Fintype.card_fin,f.fw]
  exact fy8
 have cover (i:I)(hi:i∈regular f): ∃ j,r j=i/\(1002:ℕ)=ae2:=by
  obtain⟨j,hj⟩:=ronto i hi
  exact⟨j,hj,rfl⟩
 have HO (i:I)(non:abw f i marks≠0):
   (∃ j,r j=i/\1002=abw f i marks)\/(∃ j,e j=i/\120=abw f i marks):=by
  by_cases hr:i∈regular f
  ·obtain⟨j,hj⟩:=ronto i hr
   exact Or.inl ⟨j,hj,(ueH (marks:=marks) f i hr).2.2.2.symm⟩
  by_cases hf:i∈uhD f
  ·have hmiss:=(uyf (marks:=marks) f i hf).symm
   rw[ur5] at hf
   rcases Finset.mem_union.mp hf with h₂ | h₁
   ·obtain⟨j,hj⟩:=onto₂ i h₂
    exact Or.inr ⟨Sum.inr (Sum.inl j),hj,hmiss⟩
   ·by_cases t:i∈uh6 f
    ·obtain⟨j,hj⟩:=onto₄ i t
     exact Or.inr ⟨Sum.inr (Sum.inr j),hj,hmiss⟩
    obtain⟨j,hj⟩:=onto₁ i (Finset.mem_sdiff.mpr ⟨h₁,t⟩)
    exact Or.inr ⟨Sum.inl j,hj,hmiss⟩
  ·simp[abw,hr,hf] at non
 have cd:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).1
 obtain⟨Q,E,qn,qd,Di,seed,wt,ord,van⟩:=uti
  (J:=J) (JB:=J+s) (by decide:1<wY) hs hH (Or.inr le_rfl)
  BinaryIRSProfile.domain (linePow u₀ u₁ q) r e (regular f) ae2 f.k
  (fun i=>primary f i marks) (fun i=>abw f i marks)
  (fun _=>1002) (fun _=>120) er cover HO f.fc f.F f.eq height f.irreducible f.slope f.invariant
  f.fw.le wf f.quartic f.ord f.degree f.lifted f.exactOrd (ubx.ugF u₀ u₁ q)
  d red.1 red.2.1 cd (fun i=>(ueH (marks:=marks) f _ (rmem i)).1)
  (fun i=>(ueH (marks:=marks) f _ (rmem i)).2.1)
  L ui7 (fun i=>by cases i<;>simp[ui7]<;>omega) Ln erle Lb Lf (by
   intro i
   cases i with
   | inl a=>exact(uir.mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp (mem₁ a)).1).2).2.1
   | inr t=>cases t with
    | inr c=>exact(uir.mp (Finset.mem_filter.mp (Finset.mem_inter.mp (mem₄ c)).2).1).2.1
    | inl b=>exact(ukj.mp (Finset.mem_inter.mp (mem₂ b)).2).2.1) budget
 rw[Fintype.card_fin] at Di
 exact⟨Q,E,qn,qd,Di,seed,wt,ord,van⟩
noncomputable def uo2 {u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)(tau h J T:ℕ)(marks:Bool:=true):ℤ:=
 let s:=ai1
 let H:=mixed q f.F
 let lhs:=
  (∑ i,Fintype.card (FC (primary f i marks) s q T)) +
  (regular f).card*Fintype.card (DG.acV 2412 s 1002 J (T+s*H)) +
  Fintype.card (ud2 (akX (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=>120)) +
  a1X wY (W f marks-f.WF) (s-1) q (T-H) (J-4) tau h
 let rhs:=a1X wY (W f marks) s q T J tau h +
  (∑ i,Fintype.card (FC (primary f i marks-f.k i) (s-1) q (T-H))) +
  Fintype.card (ud7 (akX (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=>120) ui7)
 (rhs:ℤ)-lhs
theorem uzW{u₀ u₁:I->K}{q:ℕ}{marks:Bool}
  (f:Model u₀ u₁ q)(d:K[X][X]):
  ajm f d marks ↔
   0 < uo2 f d.natDegree (TS d) aZk (ad0 q) marks:=by
 unfold ajm aQ2 uo2
 simp only[sub_pos,Int.ofNat_lt,uf2 _ _ _ _ _ _ _ _ (by decide:1<wY)]
def XK(q T H m k:ℕ):ℤ:=
 (rankKerD m 2258:ℤ)*(T+1)-q*tH m 2258 -
  ((rankKerD (m-k) 2257:ℤ)*((T:ℤ)-H+1)-q*tH (m-k) 2257)
def aZe(q T H n₀ n₁ n₃ nReg nFin nSh:ℕ):ℤ:=
 let c:=XK q T H 1410 2
 let a:=XK q T H 1410 1
 2097152*c+(n₀:ℤ)*(XK q T H 1410 0-c)+n₁*(a-c) +
  n₃*(XK q T H 2252 3-c)+nReg*(XK q T H 2412 2-c) +
  nFin*(XK q T H 1530 2-c)+nSh*(XK q T H 1530 1-a)
theorem uzF{u₀ u₁:I->K}{q:ℕ}{marks:Bool}(f:Model u₀ u₁ q)(T H:ℕ)
  (cap: ∀ i,f.k i<=3):
  (∑ i,XK q T H (primary f i marks) (f.k i)) =
   aZe q T H (count f.k 0) (count f.k 1) (count f.k 3)
    (regular f).card (uiB f).card (uno f).card:=by
 let c:=XK q T H 1410 2
 let a:=XK q T H 1410 1
 have term (i:I):
   XK q T H (primary f i marks) (f.k i) =
   c+(if f.k i=0 then XK q T H 1410 0-c else 0) +
    (if f.k i=1 then a-c else 0)+(if f.k i=3 then XK q T H 2252 3-c else 0) +
    (if i∈regular f then XK q T H 2412 2-c else 0) +
    (if i∈uiB f then XK q T H 1530 2-c else 0) +
    (if i∈uno f then XK q T H 1530 1-a else 0):=by
  have hi:=cap i
  by_cases deep:i∈uiB f
  ·obtain⟨kd,ex,_⟩:=ukj.mp (Finset.mem_inter.mp deep).2
   have nr:i∉regular f:=fun h=>(Finset.mem_filter.mp h).2.2 ex
   have ns:i ∉ uno f:=fun h=>(by decide:(2:ℕ)≠1)
    (kd.symm.trans (uir.mp (Finset.mem_inter.mp h).2).1)
   simp[primary,ur5,three,kd,nr,deep,ns,c,base,agw]
  by_cases sh:i∈uno f
  ·obtain⟨kd,ex,_⟩:=uir.mp (Finset.mem_inter.mp sh).2
   simp[primary,ur5,three,regular,kd,deep,sh,c,a,base,agw]<;>ring
  interval_cases k:f.k i<;>
   simp[primary,ur5,regular,three,deep,sh,k,c,a,base,ae2,ajA]<;>
   split_ifs<;>simp_all [Finset.mem_filter]
 simp only[term,Finset.sum_add_distrib,<- Finset.sum_filter,Finset.filter_mem_eq_inter,
  Finset.univ_inter,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,
  ahk.ahW,count,aZe]
 rfl
private theorem dxY(q T H m k:ℕ)(height:H<=T)
  (p:q*(2258+2*m)<=T+1)(c:q*(2257+2*(m-k))<=T-H+1):
  (Fintype.card (FC m 2258 q T):ℤ)-Fintype.card (FC (m-k) 2257 q (T-H)) =
   XK q T H m k:=by
 have a:=TB m 2258 q T p
 have b:=TB (m-k) 2257 q (T-H) c
 unfold XK
 zify [height] at a b
 omega
theorem uzG{u₀ u₁:I->K}{q:ℕ}{marks:Bool}(hq:q=1\/q=2)
  (f:Model u₀ u₁ q)(H:ℕ)(height:H<=42*q)(cap: ∀ i,f.k i<=3):
  let T:=ad0 q
  ((∑ i,Fintype.card (FC (primary f i marks) 2258 q T):ℕ):ℤ) -
   ((∑ i,Fintype.card (FC (primary f i marks-f.k i) 2257 q (T-H)):ℕ):ℤ) =
   aZe q T H (count f.k 0) (count f.k 1) (count f.k 3)
    (regular f).card (uiB f).card (uno f).card:=by
 intro T
 have aIp:30000*q<=T:=Nat.mul_le_mul_right q (by decide)
 have room (m k:ℕ)(hm:m<=12000):
   H<=T/\q*(2258+2*m)<=T+1/\q*(2257+2*(m-k))<=T-H+1:=by
  have sub:=Nat.sub_le m k
  rcases hq with rfl | rfl<;>omega
 have eq (i:I):(Fintype.card (FC (primary f i marks) 2258 q T):ℤ) -
   Fintype.card (FC (primary f i marks-f.k i) 2257 q (T-H)) =
   XK q T H (primary f i marks) (f.k i):=by
  have upper:primary f i marks<=12000:=by unfold primary;split_ifs<;>decide
  obtain⟨h,p,c⟩:=room (primary f i marks) (f.k i) upper
  exact dxY q T H _ _ h p c
 rw[<- uzF (marks:=marks) f T H cap]
 simp only[Nat.cast_sum,<- Finset.sum_sub_distrib,eq]
private theorem ufr:(∑ i∈Finset.range 120,((2258:ℤ)+2*i+1))=285360:=by
 decide+kernel
private theorem uf7:
  (∑ i∈Finset.range 120,((2258:ℤ)+2*i+1)*(3*(i:ℤ)+6762+5*i+1))=2068024880:=by
 decide+kernel
private theorem uzZ(n T H:ℕ)(ht:H<=T):
  (Fintype.card (ud2 (Fin n) 2258 6762 T H (fun _=>120)):ℤ) -
   Fintype.card (ud7 (Fin n) 2258 6762 T H (fun _=>120) (fun _=>3)) <=
   n*(856080*((T:ℤ)+1)+2068024880*H):=by
 have single:
   (∑ i:Fin 120,(((ugH 2258 6762 T H i.val).card:ℤ)-(ugN 2258 6762 T H 3 i.val).card)) <=
    856080*((T:ℤ)+1)+2068024880*H:=by
  have hsum:(∑ i∈Finset.range 120,((2258:ℤ)+2*i+1)*(3*((T:ℤ)+i*H+1)+(6762+5*(i:ℤ)+1)*H)) =
    856080*((T:ℤ)+1)+2068024880*H:=by
   have hsplit:(∑ i∈Finset.range 120,((2258:ℤ)+2*i+1)*(3*((T:ℤ)+i*H+1)+(6762+5*(i:ℤ)+1)*H)) =
     (3*((T:ℤ)+1))*(∑ i∈Finset.range 120,((2258:ℤ)+2*i+1)) +
     (H:ℤ)*(∑ i∈Finset.range 120,((2258:ℤ)+2*i+1)*(3*(i:ℤ)+6762+5*i+1)):=by
    rw[Finset.mul_sum,Finset.mul_sum,<- Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _;ring
   rw[hsplit,ufr,uf7];ring
  rw[<- hsum,<- Fin.sum_univ_eq_sum_range]
  apply Finset.sum_le_sum;intro i _
  unfold ugH ugN;rw[ar8,ar8]
  have h1:H<=T+i.val*H:=ht.trans (Nat.le_add_right ..)
  have h2:3<=6762+5*i.val:=by omega
  push_cast [Nat.cast_sub h1,Nat.cast_sub h2]
  have nn:0<=((2258:ℤ)+3*(i:ℕ)+1)*(3*(H:ℤ)):=by positivity
  nlinarith only[nn]
 have hr:(Fintype.card (ud2 (Fin n) 2258 6762 T H (fun _=>120)):ℤ) =
   (n:ℤ)*(∑ i:Fin 120,((ugH 2258 6762 T H i.val).card:ℤ)):=by
  simp only[ud2,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 have hc:(Fintype.card (ud7 (Fin n) 2258 6762 T H (fun _=>120) (fun _=>3)):ℤ) =
   (n:ℤ)*(∑ i:Fin 120,((ugN 2258 6762 T H 3 i.val).card:ℤ)):=by
  simp only[ud7,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 rw[hr,hc,<- mul_sub,<- Finset.sum_sub_distrib]
 exact mul_le_mul_of_nonneg_left single (Nat.cast_nonneg n)
private theorem uza:
  (∑ i∈Finset.range 120,((2258:ℤ)+2*i+1)*(1*(i:ℤ)+6762+5*i+1))=2033491080:=by
 decide+kernel
private theorem usb(n T H:ℕ)(ht:H<=T):
  (Fintype.card (ud2 (Fin n) 2258 6762 T H (fun _=>120)):ℤ) -
   Fintype.card (ud7 (Fin n) 2258 6762 T H (fun _=>120) (fun _=>1)) <=
   n*(285360*((T:ℤ)+1)+2033491080*H):=by
 have single:
   (∑ i:Fin 120,(((ugH 2258 6762 T H i.val).card:ℤ)-(ugN 2258 6762 T H 1 i.val).card)) <=
    285360*((T:ℤ)+1)+2033491080*H:=by
  have hsum:(∑ i∈Finset.range 120,((2258:ℤ)+2*i+1)*(1*((T:ℤ)+i*H+1)+(6762+5*(i:ℤ)+1)*H)) =
    285360*((T:ℤ)+1)+2033491080*H:=by
   have hsplit:(∑ i∈Finset.range 120,((2258:ℤ)+2*i+1)*(1*((T:ℤ)+i*H+1)+(6762+5*(i:ℤ)+1)*H)) =
     (1*((T:ℤ)+1))*(∑ i∈Finset.range 120,((2258:ℤ)+2*i+1)) +
     (H:ℤ)*(∑ i∈Finset.range 120,((2258:ℤ)+2*i+1)*(1*(i:ℤ)+6762+5*i+1)):=by
    rw[Finset.mul_sum,Finset.mul_sum,<- Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _;ring
   rw[hsplit,ufr,uza];ring
  rw[<- hsum,<- Fin.sum_univ_eq_sum_range]
  apply Finset.sum_le_sum;intro i _
  unfold ugH ugN;rw[ar8,ar8]
  have h1:H<=T+i.val*H:=ht.trans (Nat.le_add_right ..)
  have h2:1<=6762+5*i.val:=by omega
  push_cast [Nat.cast_sub h1,Nat.cast_sub h2]
  have nn:0<=((2258:ℤ)+3*(i:ℕ)+1)*(1*(H:ℤ)):=by positivity
  nlinarith only[nn]
 have hr:(Fintype.card (ud2 (Fin n) 2258 6762 T H (fun _=>120)):ℤ) =
   (n:ℤ)*(∑ i:Fin 120,((ugH 2258 6762 T H i.val).card:ℤ)):=by
  simp only[ud2,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 have hc:(Fintype.card (ud7 (Fin n) 2258 6762 T H (fun _=>120) (fun _=>1)):ℤ) =
   (n:ℤ)*(∑ i:Fin 120,((ugN 2258 6762 T H 1 i.val).card:ℤ)):=by
  simp only[ud7,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 rw[hr,hc,<- mul_sub,<- Finset.sum_sub_distrib]
 exact mul_le_mul_of_nonneg_left single (Nat.cast_nonneg n)
private theorem aO0(n₁ n₂ n₄ T H:ℕ)(ht:H<=T):
  (Fintype.card (ud2 (akX n₁ n₂ n₄) 2258 6762 T H (fun _=>120)):ℤ) -
   Fintype.card (ud7 (akX n₁ n₂ n₄) 2258 6762 T H (fun _=>120) ui7) <=
   n₁*(856080*((T:ℤ)+1)+2068024880*H) +
   n₂*(285360*((T:ℤ)+1)+2033491080*H) +
   n₄*(285360*((T:ℤ)+1)+2033491080*H):=by
 have a:=uzZ n₁ T H ht
 have b:=usb n₂ T H ht
 have c:=usb n₄ T H ht
 conv_lhs=>rhs;rw[Fintype.card_sigma]
 conv_lhs=>lhs;rw[Fintype.card_sigma]
 rw[Fintype.card_sigma,Fintype.card_sigma] at a b c
 simp only[akX,Fintype.sum_sum_type,ui7,Sum.elim_inl,Sum.elim_inr,Nat.cast_add] at a b c ⊢
 rw[add_sub_add_comm,add_sub_add_comm]
 rw[<-add_assoc];exact add_le_add (add_le_add a b) c
def OO(n₀ n₁ n₃ E f:ℤ):ℤ:=
 8366199827-2004*(n₀+n₁+E)-320*n₃+240*f
def afL(q h:ℕ)(W tau:ℤ):ℤ:=
 let T:ℤ:=904064643*q
 (W+1)*((T+1)*10174543-q*34397587375-h*1920034979) -
  (T+1)*36068438697224086+q*144516916363653291130+h*11341423796603974778 -
  tau*((T+1)*1920034979-q*10816038001997-h*2168200456581)
def afK(q H h:ℕ)(W WF tau:ℤ):ℤ:=
 let T:ℤ:=904064643*q
 (W-WF+2)*((T-H+1)*10161008-q*34326426403-h*1917485697) -
  (T-H+1)*35993821101367322+q*144108637854377663110+h*11317317661224548622 -
  tau*((T-H+1)*1917485697-q*10793048572405-h*2164362935905)
def aQZ(q H:ℕ)(n₀ n₁ n₃ nReg f r₄:ℤ):ℤ:=
 let T:ℕ:=904064643*q
 let c:=XK q T H 1410 2
 let a:=XK q T H 1410 1
 2097152*c+n₀*(XK q T H 1410 0-c)+n₁*(a-c) +
  n₃*(XK q T H 2252 3-c)+nReg*(XK q T H 2412 2-c) +
  f*(XK q T H 1530 1-a) +
  nReg*2945880*((T:ℤ)+2258*H+1)+f*(856080*((T:ℤ)+1)+2068024880*H)-r₄*(570720*((T:ℤ)+1))
def KX(q H h:ℕ)(t n₀ n₁ n₃ E f r₄ tau:ℤ):ℤ:=
 let W:=OO n₀ n₁ n₃ E f
 afL q h W tau-afK q H h W (t+5242874) tau -
  2*aQZ q H n₀ n₁ n₃ (2097152-n₀-n₁-n₃-E) f r₄
def ai0(q:ℕ)(t n₀ n₁ n₃ E f r₄ tau:ℤ):Prop:=
 (1048575*(4504+2258)+2258*tau<=OO n₀ n₁ n₃ E f) /\
 (1048575*(4504+2258-5)+2257*tau<=OO n₀ n₁ n₃ E f-(t+5242874)) /\
 0 < KX q (5*q) 0 t n₀ n₁ n₃ E f r₄ tau /\
 0 < KX q (42*q) 0 t n₀ n₁ n₃ E f r₄ tau /\
 0 < KX q (42*q) (37*q) t n₀ n₁ n₃ E f r₄ tau
theorem uzJ(q H h:ℕ)(hq:q=1\/q=2)
  (_lo:5*q<=H)(hi:H<=42*q)(seed:h+5*q<=H)
  (t n₀ n₁ n₃ E f r₄ tau:ℤ)(positive:ai0 q t n₀ n₁ n₃ E f r₄ tau):
  0 < KX q H h t n₀ n₁ n₃ E f r₄ tau:=by
 obtain⟨_,_,p₀,p₁,p₂⟩:=positive
 have eq:37*(q:ℤ)*KX q H h t n₀ n₁ n₃ E f r₄ tau =
   (42*(q:ℤ)-H)*KX q (5*q) 0 t n₀ n₁ n₃ E f r₄ tau +
   ((H:ℤ)-5*q-h)*KX q (42*q) 0 t n₀ n₁ n₃ E f r₄ tau +
   h*KX q (42*q) (37*q) t n₀ n₁ n₃ E f r₄ tau:=by
  unfold KX afL afK aQZ XK
  push_cast
  ring
 have qp:0<q:=by omega
 have a:0<=42*(q:ℤ)-H:=by omega
 have b:0<=(H:ℤ)-5*q-h:=by omega
 have c:0<=(h:ℤ):=by omega
 by_contra! jR
 have left:=mul_nonpos_of_nonneg_of_nonpos (by positivity:0<=37*(q:ℤ)) jR
 rcases(show 0<42*(q:ℤ)-H\/0<(H:ℤ)-5*q-h\/0<(h:ℤ) by omega) with e | e | e
 ·have ap:=mul_pos e p₀;have bp:=mul_nonneg b p₁.le;have cp:=mul_nonneg c p₂.le;omega
 ·have ap:=mul_nonneg a p₀.le;have bp:=mul_pos e p₁;have cp:=mul_nonneg c p₂.le;omega
 ·have ap:=mul_nonneg a p₀.le;have bp:=mul_nonneg b p₁.le;have cp:=mul_pos e p₂;omega
def an8{u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)(tau:ℕ)(marks:Bool:=true):Prop:=
 ai0 q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3)
  (tM f) (uhD f).card (uh6 f).card tau
private theorem uf1(r n₀ n₁ n₃ E f:ℕ)(part:n₀+n₁+n₃+r+E=2097152):
  (acP r n₃ f:ℤ)=OO n₀ n₁ n₃ E f:=by
 have nz:1<=2*(base*GJ+(ae2*r+ajA*n₃)+agw*f):=
  (by decide:1<=2*(base*GJ)).trans
   (Nat.mul_le_mul_left _ ((Nat.le_add_right ..).trans (Nat.le_add_right ..)))
 unfold acP OO
 push_cast [Nat.cast_sub nz]
 norm_num[base,GJ,ae2,ajA,agw]
 omega
private theorem uzg(q W WF tau:ℕ)(n₀ n₁ n₃ E f r₄:ℤ)
  (w:(W:ℤ)=OO n₀ n₁ n₃ E f)
  (pass:ai0 q ((WF:ℤ)-5242874) n₀ n₁ n₃ E f r₄ tau):
  1048575*(4504+2258)+2258*tau<=W/\1048575*(4500+2257)+2257*tau<=W-WF/\WF<=W:=by
 obtain⟨sr,cr,_,_,_⟩:=pass
 rw[<- w] at sr cr
 exact⟨by omega,by omega,by omega⟩
private theorem dyU(q H h:ℕ)(hq:q=1\/q=2)(height:H<=42*q)(bound:h+5*q<=H):
  q*(4504+2258)+h*2258<=ad0 q+1/\q*(4504+2258-5)+h*2257<=ad0 q-H+1/\H<=ad0 q:=by
 rcases hq with rfl | rfl<;>simp only[ad0]<;>omega
private theorem upv(q h W tau:ℕ):
  ag4 1048575 W 2258 q (ad0 q) 4504 tau h 1=afL q h W tau:=by
 rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide)]
 rw[Vi]
 norm_num[afL,ad0]
private theorem upn(q H h W WF tau:ℕ)(hWF:WF<=W)(hH:H<=ad0 q):
  ag4 1048575 (W-WF) 2257 q (ad0 q-H) 4500 tau h 2 =
   afK q H h W WF tau:=by
 rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide)]
 rw[VA]
 norm_num[afK,ad0,Nat.cast_sub hWF,Nat.cast_sub hH]
private theorem uzH{u₀ u₁:I->K}{q:ℕ}{f:Model u₀ u₁ q}
  (cap: ∀ i,f.k i<=3):
  count f.k 0+count f.k 1+count f.k 3+(regular f).card+tM f=2097152:=by
 have regs:(regular f).card<=count f.k 2:=by
  unfold regular count
  apply Finset.card_le_card
  intro i hi
  obtain⟨hu,hok⟩:=Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨hu,hok.1⟩
 have part:=ucg.aUN (Finset.univ:Finset I) f.k cap (fun _=>1)
 simp only[Finset.sum_const,smul_eq_mul,Finset.card_univ,ahk.ahW,mul_one] at part
 change 2097152=count f.k 0+count f.k 1+count f.k 2+count f.k 3 at part
 unfold tM
 omega
private theorem uzd(W WF:ℤ)(q H h:ℕ)
  (t n₀ n₁ n₃ nReg E f r₄ tau:ℤ)(part:n₀+n₁+n₃+nReg+E=2097152)
  (ww:W=OO n₀ n₁ n₃ E f)(tw:WF=t+5242874):
  afL q h W tau-afK q H h W WF tau-2*aQZ q H n₀ n₁ n₃ nReg f r₄ =
   KX q H h t n₀ n₁ n₃ E f r₄ tau:=by
 unfold KX
 have rr:nReg=2097152-n₀-n₁-n₃-E:=by omega
 rw[ww,tw,rr]
private theorem umo:
  rankKerD 1408 2257=2705009472/\tH 1408 2257=5119566692064:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private theorem umn:
  rankKerD 1409 2257=2709182930/\tH 1409 2257=5129033268505:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private theorem cqh:
  rankKerD 1410 2257=2713360055/\tH 1410 2257=5138511733360:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private theorem bxV:
  rankKerD 1410 2258=2714354810/\tH 1410 2258=5141692296680:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private theorem usM:
  rankKerD 2410 2257=8892388651/\tH 2410 2257=22152670509500:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private theorem cqi:
  rankKerD 2412 2258=8911990203/\tH 2412 2258=22216442870532:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private theorem usO:
  rankKerD 2252 2258=7634311528/\tH 2252 2258=18284179914877:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private theorem usN:
  rankKerD 2249 2257=7608929250/\tH 2249 2257=18206034799875:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private theorem umq:
  rankKerD 1530 2258=3242703930/\tH 1530 2258=6368683792290:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private theorem usL:
  rankKerD 1528 2257=3232287652/\tH 1528 2257=6342919449614:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private theorem umr:
  rankKerD 1529 2257=3236908290/\tH 1529 2257=6353875910415:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
attribute [local irreducible] rankKerD tH in
private theorem uzh(q H:ℕ)(hq:q=1\/q=2)(height:H<=42*q):
  let T:=ad0 q
  XK q T H 1530 2-XK q T H 1410 2 +
   (285360*((T:ℤ)+1)+2033491080*H) <=
  XK q T H 1530 1-XK q T H 1410 1 +
   (856080*((T:ℤ)+1)+2068024880*H):=by
 rcases hq with rfl | rfl<;>
  norm_num[ad0,XK,umq.1,umq.2,usL.1,usL.2,
   umo.1,umo.2,umn.1,umn.2,bxV.1,bxV.2,
   umr.1,umr.2]<;>omega
theorem uzX{u₀ u₁:I->K}{q:ℕ}{marks:Bool}(hq:q=1\/q=2)(f:Model u₀ u₁ q)
  (wfLo:5242874<=f.WF)(height:mixed q f.F<=42*q)
  (cap: ∀ i,f.k i<=3)
  (d:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (pass:an8 f d.natDegree marks):ajm f d marks:=by
 let H:=mixed q f.F
 let h:=TS d
 let T:=ad0 q
 let tau:=d.natDegree
 let t:ℤ:=(f.WF:ℤ)-5242874
 let n₀:=count f.k 0
 let n₁:=count f.k 1
 let n₃:=count f.k 3
 let nR:=(regular f).card
 let n₄:=(uh6 f).card
 let nF:=(uhD f).card
 let nE:=tM f
 let wt:=W f marks
 have part:n₀+n₁+n₃+nR+nE=2097152:=uzH cap
 have intPart:(n₀:ℤ)+n₁+n₃+nR+nE=2097152:=by exact_mod_cast part
 have weight:(wt:ℤ)=OO n₀ n₁ n₃ nE nF:=
  uf1 nR n₀ n₁ n₃ nE nF part
 obtain⟨sr,cr,hW⟩:=uzg q wt f.WF tau n₀ n₁ n₃ nE nF n₄ weight pass
 have seed:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).2.2
 have Hhi:H<=42*q:=height
 obtain⟨sT,cT,hT⟩:=dyU q H h hq Hhi seed
 have src:=(ufl 1048575 wt 2258 q T 4504 tau h (by decide) (by simpa only [Nat.mul_comm tau] using sr) sT).1
 have cof:=(ufl 1048575 (wt-f.WF) 2257 q (T-H) 4500 tau h (by decide) (by simpa only [Nat.mul_comm tau] using cr) cT).2
 rw[upv] at src
 rw[upn _ _ _ _ _ _ hW hT] at cof
 have p:=uzG (marks:=marks) hq f H Hhi cap
 have ex:=aO0 (ukc f).card (uiB f).card (uh6 f).card T H hT
 have rr:(Fintype.card (DG.acV 2412 2258 1002 4504 (T+2258*H)):ℤ)
   = 2945880*((T:ℤ)+2258*H+1):=by
  rw[DG.aUG 2412 2258 1002 4504 _ (by decide) (by decide)]
  norm_num[uf4.cbS,Nat.cast_mul,Nat.cast_add]
 have zt:0<=t:=by dsimp[t];omega
 have positive:=uzJ q H h hq (by omega) Hhi seed t n₀ n₁ n₃ nE nF n₄ tau pass
 rw[<- uzd (wt:ℤ) f.WF q H h t n₀ n₁ n₃ nR nE nF n₄ tau intPart weight (by dsimp[t];ring)] at positive
 apply(uzW f d).mpr
 unfold uo2
 simp only[ai1,aZk,show wY=1048575 from rfl,
  show 2258-1=2257 by decide,show 4504-4=4500 by decide,
  show 4504+2258=6762 by decide,Nat.cast_add,Nat.cast_mul]
 unfold aQZ at positive
 unfold aZe at p
 dsimp only[T,H,h,tau,n₀,n₁,n₃,nR,nF,n₄,nE,wt,ad0] at src cof p ex rr positive ⊢
 have deepBound:=mul_le_mul_of_nonneg_left (uzh q H hq Hhi)
  (Int.natCast_nonneg (uiB f).card)
 dsimp only[H,ad0] at deepBound
 rw[drS,Nat.cast_add] at positive
 rw[rr]
 rw[dr5,Nat.cast_add] at p positive
 have hn:=mul_nonneg (Int.natCast_nonneg (uh6 f).card) (Int.natCast_nonneg (mixed q f.F))
 linarith only[src,cof,p,ex,positive,deepBound,hn]
def uos(q:ℕ)(corner:Fin 3)(t n₀ n₁ n₃ E f r₄ tau:ℤ):ℤ:=
 KX q (![5*q,42*q,42*q] corner) (![0,0,37*q] corner) t n₀ n₁ n₃ E f r₄ tau
attribute [local irreducible] rankKerD tH in
theorem ux3(q:ℕ)(hq:q=1\/q=2)(corner:Fin 3)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hn0:0<=n₀)(hn1:0<=n₁)(hn3:0<=n₃)(hE:0<=E)(htau:0<=tau)
  (hf:0<=f)(hr:0<=r₄)(tauCap:tau<=434716)(hfail:uos q corner t n₀ n₁ n₃ E f r₄ tau<=0):
  -1055085810174+4000000*t+6291236*n₀+3002484*n₁-3936934*n₃-1003584*tau+113593*f+449342*r₄-283382*E<=0:=by
 rcases hq with rfl | rfl<;>fin_cases corner<;>
  norm_num[KX,afL,afK,OO,aQZ,XK,uos,
   umq.1,umq.2,umr.1,umr.2,
   umo.1,umo.2,umn.1,umn.2,cqh.1,cqh.2,
   bxV.1,bxV.2,usM.1,usM.2,cqi.1,cqi.2,
   usO.1,usO.2,usN.1,usN.2] at hfail<;>
  linarith only[hfail,hn0,hn1,hn3,hE,htau,hf,hr,tauCap]
private theorem bQC(q:ℕ)(hq:q=1\/q=2)(corner:Fin 3)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}(hn0:0<=n₀)(hn1:0<=n₁)(hn3:0<=n₃)(hE:0<=E)
  (htau:0<=tau)(hf:0<=f)(hr:0<=r₄)
  (tauCap:tau<=434716)
  (sx:n₀+n₁<=268840)(se:E+3*n₃<=299640)
  (hh:4024812*262144+10000000+1003588*tau<=4000000*t+6291243*n₀+3002490*n₁-3936928*n₃+113582*f+449342*r₄-283376*E):0<uos q corner t n₀ n₁ n₃ E f r₄ tau:=by
 by_contra! jR
 have hc:=ux3 q hq corner hn0 hn1 hn3 hE htau hf hr tauCap jR
 linarith only[hc,hh,htau,hf,hr,hE,hn0,hn1,hn3,tauCap,sx,se]
theorem uxc(q:ℕ)(hq:q=1\/q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (ht0:0<=t)(hthi:t<=434716)
  (hn0:0<=n₀)(hn1:0<=n₁)(hn3:0<=n₃)(hE:0<=E)(htau0:0<=tau)
  (h01:t+2*(n₀+n₁)<=537680)(hEn3:E+n₃<=299640)(htau_le:tau<=t)
  (hf:0<=f)(hr:0<=r₄)(hr_le:r₄<=f)
  (nzc:1000*t+1317*(n₀+n₁)<=324779000+1145*n₃)(ev47:E+3*n₃<=299640)
  (hineq:4024812*262144+10000000+1003588*tau<=4000000*t+6291243*n₀+3002490*n₁-3936928*n₃+113582*f+449342*r₄-283376*E):
  ai0 q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold ai0
 refine⟨?_,?_,?_⟩
 ·unfold OO;omega
 ·unfold OO;omega
 ·exact⟨bQC q hq 0 hn0 hn1 hn3 hE htau0 hf hr (htau_le.trans hthi) (by clear*-ht0 h01;omega) ev47 hineq,
   bQC q hq 1 hn0 hn1 hn3 hE htau0 hf hr (htau_le.trans hthi) (by clear*-ht0 h01;omega) ev47 hineq,
   bQC q hq 2 hn0 hn1 hn3 hE htau0 hf hr (htau_le.trans hthi) (by clear*-ht0 h01;omega) ev47 hineq⟩
private theorem uzL{u₀ u₁:I->K}{q:ℕ}(_f:Model u₀ u₁ q):
  2097152*(42*q)+axv q <=
   5940000000000000000*q-500000000*q-acI q-acH q:=by
 unfold acI acH
 simp only[axv]
 omega
private theorem uxt{u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q):
  (regular f).card<=2097152:=
 (Finset.card_le_univ _).trans (le_of_eq ahk.ahW)
theorem uzB{u₀ u₁:I->K}{q:ℕ}{marks:Bool}(hq:q=1\/q=2)
  (f:Model u₀ u₁ q)(wfLo:5242874<=f.WF)(wfHi:f.WF<=5677590)
  (height:mixed q f.F<=42*q)
  (den:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (cap: ∀ i,f.k i<=3)(ev:tM f+3*(three f).card<=299640)
  (smallOnes:count f.k 1<=262535)
  (S:Finset K)(P:K->K[X])(Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (Hz f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
  (fy8:ajm f den marks):
  PC u₀ u₁ q S P Az
   (5940000000000000000*q-500000000*q-acI q-acH q):=by
 have many: ∀ z∈S,GJ<=(Az z).card:=by
  intro z hz
  obtain⟨d⟩:=native z hz
  exact(by decide:GJ<=ubx.A).trans (d.fitSet ▸ d.D.hAz_card)
 let H:=mixed q f.F
 have hT:H<=ad0 q:=height.trans (Nat.mul_le_mul_right q (by decide))
 have wf:wY-1<=f.WF:=(by decide:wY-1<=5242874).trans wfLo
 obtain⟨Q',E',qn',qd',loss',zcap',weight',order',root'⟩:=uy5 f den red
  ai1 aZk (ad0 q) H (by decide) hT (by decide) le_rfl wf fy8
 have comb:(uhD f).card<=45000:=by
  rw[u2x]
  exact min_le_left _ _
 have qw':tG Q' wY<=aQY:=ufw wfHi comb (by omega) weight'
 have zc' (j a:ℕ):((Q'.coeff j).coeff a).natDegree<=azc q:=
  (zcap' j a).trans (uyx q H height)
 have van' (z:K)(hz:z∈S)(he:z ∉ E'):BCHKSSubstitutionVanish.triEval Q' z (P z)=0:=by
  obtain⟨d⟩:=native z hz
  have pd:(P z).natDegree<=wY:=d.message ▸ d.D.hPdeg
  have onF:evalContact (ubu f.F z) (P z)=0:=by
   rw[<- d.message,<- d.aed]
   unfold lY.kA.F
   exact d.D.hFvan
  have fit (i:I):i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z:=by
   rw[ubx.udz,<- d.fitSet,d.fullFits,d.message,d.received]
  exact root' z he (P z) (Az z) pd onF fit (a5z (marks:=marks) d (many z hz))
 have deficit' (z:K)(hz:z∈S):
   (tG Q' wY:ℤ) -
    (∑ i∈Az z,(Da Q' (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
    2*(base:ℤ)*((Az z).card-(ubx.A:ℤ))<=aQ7:=by
  obtain⟨d⟩:=native z hz
  have ch:G_val f.WF f.k (Az z)=(f.WF:ℤ)-1048574 - ∑ i∈Az z,(2*(f.k i:ℤ)-1):=
   uld.uz9 d cap
  have forced:three f⊆Az z:=upI d
  have eq:(uhD f).card<=(Az z∩uhD f).card+45000:=by omega
  have hdef:=ufv _ f.WF _ _ _ _ _ _ _ _ weight' eq wf (gap z hz) ch
   (bGd (marks:=marks) forced cap
    (fun i=>Da Q' (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)) order')
  have hA:(GJ:ℤ)<=(ubx.A:ℤ):=by decide
  have dLU:(0:ℤ)<=2*(base:ℤ):=by decide
  nlinarith only[hdef,hA,dLU]
 have ticket:adN u₀ u₁ q (S \ E') P Az (axv q):=
  adN.lineOrder Q' base byH (azc q) aQY aQ7 (usQ q)
   (uzE q hq) qn' qd' zc' qw'
   (fun z hz=>van' z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
   (fun z hz=>deficit' z (Finset.mem_sdiff.mp hz).1)
 refine⟨E',1,fun _=>S \ E',fun _=>axv q,fun _=>Finset.sdiff_subset, ?_,fun _=>ticket, ?_⟩
 ·intro z hz
  by_cases zz:z∈E'
  ·exact Finset.mem_union_left _ zz
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,zz⟩⟩)
 ·rw[Fin.sum_univ_one]
  exact(Nat.add_le_add_right (loss'.trans (Nat.mul_le_mul (uxt f) height)) _).trans (uzL f)
end ProximityPrize.SubmissionBinaryLower.ufn.bNF
end
section
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ufn
open Nq
inductive cq7 (cover:Prop)(t n₀ n₁ n₃ tau E F r₄:ℤ):Prop
 | one
  (paid:ado bGg 4001610 1000 t n₀ n₁ n₃ tau E F r₄)
  (flat:ado bys 4017610 1000 t n₀ n₁ n₃ tau E F r₄)
  (xo0:ado bmY 4200000 0 t n₀ n₁ n₃ tau E F r₄)
  (xo2:ado btb 4200001 0 t n₀ n₁ n₃ tau E F r₄)
  (xo4:ado bmZ 5224448 0 t n₀ n₁ n₃ tau E F r₄)
 | twoZero
  (flat:ado bNS 4006410 1000 t n₀ n₁ n₃ tau E F r₄)
  (bz0:ado bhU 4199997 0 t n₀ n₁ n₃ tau E F r₄)
  (bz1:ado bde 4200000 0 t n₀ n₁ n₃ tau E F r₄)
 | twoFirst
  (bj0:ado a9q 4200003 0 t n₀ n₁ n₃ tau E F r₄)
  (xj0:ado bdQ 4199998 0 t n₀ n₁ n₃ tau E F r₄)
 | twoDeep
  (bd0:ado bmw 3999978 0 t n₀ n₁ n₃ tau E F r₄)
  (bd1:ado bmx 3999979 0 t n₀ n₁ n₃ tau E F r₄)
  (bd2:ado bhS 3999980 0 t n₀ n₁ n₃ tau E F r₄)
  (bd3:ado bhT 3999979 0 t n₀ n₁ n₃ tau E F r₄)
  (xd0:ado a8X 3999978 0 t n₀ n₁ n₃ tau E F r₄)
  (xd8:ado bhN 3999989 0 t n₀ n₁ n₃ tau E F r₄)(hc:cover)
end ProximityPrize.SubmissionBinaryLower.ufn
namespace ProximityPrize.SubmissionBinaryLower.ufn
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl ucZ Fa ucK lY ubQ
open ucg ucb LG sY Ef Nq
open udD (G_val)
open udj (three)
open scoped Classical
set_option maxHeartbeats 5500000
set_option maxRecDepth 6500
local notation "Fld" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private theorem iGX{t n₀ n₁ n₃ tau E F r₄:ℤ}
 (hn0:0<=n₀)(hn1:0<=n₁)(hE:0<=E)(hf:0<=F)(hr:0<=r₄)
 (hSh:1000*t+1278*(2*n₀+n₁)<=319555000+1210*n₃)
 (hNoDirect:4000000*t+6291243*n₀+3002490*n₁+113582*F+449342*r₄<=
     3936928*n₃+283376*E+1003588*tau+1055090316927)
 (bj0:ado a9q 4200003 0 t n₀ n₁ n₃ tau E F r₄)
 (xj0:ado bdQ 4199998 0 t n₀ n₁ n₃ tau E F r₄):False:=by
 simp only[ado,a9q,bdQ] at bj0 xj0
 linarith only[hn0,hn1,hE,hf,hr,hSh,hNoDirect,bj0,xj0]
theorem iAr{u₀ u₁:I->Fld}{q:ℕ}(hq:q=1\/q=2)
 (f:Model u₀ u₁ q)(wfLo:5242874<=f.WF)(wfHi:f.WF<=5677590)
 (height:mixed q f.F<=42*q)(cap:∀ i,f.k i<=3)
 (ev38:tM f+3*(three f).card<=299640)
 (ones:count f.k 1<=262535)
 (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=537680)
 (sh69:1000*(f.WF-5242874)+1278*(2*count f.k 0+count f.k 1)<=319555000+1210*count f.k 3)
 (middle38:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=324779000+1145*count f.k 3)
 (deriv:1000*(f.WF-5242874)+1360*(count f.k 0+count f.k 1)<337685001+1053*count f.k 3)
 (den:Fld[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) den)
 (S:Finset Fld)(P:Fld->Fld[X])(Az:Fld->Finset I)
 (native:∀ z∈S,Nonempty (Hz f z (P z) (Az z)))
 (gap:∀ z∈S,G_val f.WF f.k (Az z)<86001)
 :
 let t:ℤ:=(f.WF:ℤ)-5242874
 let n₀:ℤ:=count f.k 0
 let n₁:ℤ:=count f.k 1
 let n₃:ℤ:=count f.k 3
 let E:ℤ:=tM f
 let F:ℤ:=(uhD f).card
 let r₄:ℤ:=(uh6 f).card
 let tau:ℤ:=den.natDegree
 let gapMax:=t+4*n₀+2*n₁-2*n₃-234963
 (noPay:1000000*t+2284487*n₀+1142110*n₁<=1125920*n₃+108072*tau+286389999999) ->
 (geo:16*n₃+E+2097176<=8*t+12*n₀+7*n₁) ->
 (wideGeo:4*E+31*n₃+4194354<=17*t+26*n₀+16*n₁+tau) ->
 (GA:2*E<=t+tau) ->
 (markCount:F<=n₁+E) ->
 (fourthCount:r₄<=n₁) ->
 (tauLe:tau<=t) ->
 (hUncap:F<45000) ->
 (legacy:tK.paid ulU 3997610 t n₀ n₁ n₃ tau E F r₄) ->
 (invoice:cq7 (tM f<=(uiB f).card/\Nq.deep81 t n₀ n₁ n₃ tau E (aaK.clearTail f).card) t n₀ n₁ n₃ tau E F r₄) ->
 (hiGap:30000<gapMax) ->
 PC u₀ u₁ q S P Az (5940000000000000000*q-500000000*q-acI q-acH q):=by
 intro t n₀ n₁ n₃ E F r₄ tau gapMax noPay geo wideGeo GA markCount fourthCount tauLe hUncap legacy invoice hiGap
 have hn0:0<=n₀:=Int.natCast_nonneg _
 have hn1:0<=n₁:=Int.natCast_nonneg _
 have hn3:0<=n₃:=Int.natCast_nonneg _
 have hE:0<=E:=Int.natCast_nonneg _
 have hf:0<=F:=Int.natCast_nonneg _
 have hr:0<=r₄:=Int.natCast_nonneg _
 have htau0:0<=tau:=Int.natCast_nonneg _
 have hr_le:r₄<=F:=Int.ofNat_le.mpr (Finset.card_le_card Finset.inter_subset_left)
 have hfhi:F<=45000:=le_of_lt hUncap
 have ht0:0<=t:=by clear*-wfLo;dsimp only[t];omega
 have hthi:t<=434716:=by clear*-wfHi;dsimp only[t];omega
 have h01:t+2*(n₀+n₁)<=537680:=by clear*-wfLo plane;dsimp only[t,n₀,n₁];omega
 have hSh:1000*t+1278*(2*n₀+n₁)<=319555000+1210*n₃:=by clear*-wfLo sh69;dsimp only[t,n₀,n₁,n₃];omega
 have nzc:1000*t+1317*(n₀+n₁)<=324779000+1145*n₃:=by clear*-wfLo middle38;dsimp only[t,n₀,n₁,n₃];omega
 have hD:1000*t+1360*(n₀+n₁)<=337685000+1053*n₃:=by clear*-wfLo deriv;dsimp only[t,n₀,n₁,n₃];omega
 have ev47:E+3*n₃<=299640:=by
  have eq:(three f).card=count f.k 3:=rfl
  clear*-eq ev38
  dsimp only[E,n₃]
  omega
 by_cases direct:4024812*262144+10000000+1003588*tau+3936928*n₃+283376*E<=
     4000000*t+6291243*n₀+3002490*n₁+113582*F+449342*r₄
 ·have MS:4024812*262144+10000000+1003588*tau<=4000000*t+6291243*n₀+3002490*n₁-
       3936928*n₃+113582*F+449342*r₄-283376*E:=by linarith only[direct]
  have pass:bNF.an8 f den.natDegree false:=
   bNF.uxc (t:=t) (n₀:=n₀) (n₁:=n₁) (n₃:=n₃) (E:=E) (f:=F) (r₄:=r₄) (tau:=tau) q hq
    ht0 hthi hn0 hn1 hn3 hE htau0 h01 (by clear*-ev47 hn3;omega)
    tauLe hf hr hr_le nzc ev47 MS
  exact bNF.uzB hq f wfLo wfHi height den red cap ev38 ones
   S P Az native gap (bNF.uzX hq f wfLo height cap den red pass)
 have hNoDirect:4000000*t+6291243*n₀+3002490*n₁+113582*F+449342*r₄<=
     3936928*n₃+283376*E+1003588*tau+1055090316927:=by clear*-direct;omega
 have hLegacy:3936928*n₃+283376*E+1003588*tau+1047959475840<=
     4000000*t+6291243*n₀+3002490*n₁+56791*F+224671*r₄:=by
  simp only[tK.paid,ulU] at legacy
  linarith only[legacy]
 have realGap (z:Fld)(hz:z∈S):G_val f.WF f.k (Az z)<=gapMax:=by
  obtain⟨d⟩:=native z hz
  have many:ueX.GJ<=(Az z).card:=(by decide:ueX.GJ<=ubx.A).trans (d.fitSet ▸ d.D.hAz_card)
  have split (i:I):
     2*(f.k i:ℤ)-1=3-(if f.k i=0 then 4 else 0)-
       (if f.k i=1 then 2 else 0)+(if f.k i=3 then 2 else 0):=by
   have hi:=cap i
   interval_cases f.k i<;>decide
  have forced:=bNF.upI d
  have one (k:ℕ):((Az z).filter (fun i=>f.k i=k)).card<=count f.k k:=
   Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
  have third:(Az z).filter (fun i=>f.k i=3)=three f:=by
   ext i
   simp only[Finset.mem_filter,three,Finset.mem_univ,true_and]
   exact⟨And.right,fun hi=>⟨forced (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩),hi⟩⟩
  have charge:=uld.uz9 d cap
  rw[charge]
  simp_rw[split]
  rw[Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_sub_distrib]
  simp only[Finset.sum_ite,Finset.sum_const_zero,add_zero,Finset.sum_const,nsmul_eq_mul,
   third,show (three f).card=count f.k 3 from rfl]
  have manyZ:(1476421:ℤ)<=(Az z).card:=by exact_mod_cast many
  have h0:(((Az z).filter (fun i=>f.k i=0)).card:ℤ)<=count f.k 0:=by exact_mod_cast one 0
  have h1:(((Az z).filter (fun i=>f.k i=1)).card:ℤ)<=count f.k 1:=by exact_mod_cast one 1
  dsimp [gapMax,t,n₀,n₁,n₃]
  linarith only[manyZ,h0,h1]
 cases invoice with
 | one paid flat xo0 xo2 xo4=>
  have pass:cQU.an8 f den.natDegree false:=
   cQU.paid (t:=t) (n₀:=n₀) (n₁:=n₁) (n₃:=n₃) (E:=E) (f:=F) (r₄:=r₄) (tau:=tau) q hq
    hn0 hn1 hE hf ev47 hfhi fourthCount noPay hLegacy (by simp only[ado,bmZ] at xo4;linarith only[xo4]) htau0 markCount geo
  exact cQU.uzB hq f wfLo wfHi height den red cap ev38 ones S P Az native gap
   (cQU.uzX (marks:=false) hq f wfLo height cap den red pass)
 | twoZero flat bz0 bz1=>
  have pass:cQl.an8 f den.natDegree false:=
   cQl.paid (t:=t) (n₀:=n₀) (n₁:=n₁) (n₃:=n₃) (E:=E) (f:=F) (r₄:=r₄) (tau:=tau) q hq
    hn0 hE hf hr hfhi fourthCount (by linarith only[geo]) noPay hLegacy
    (by simp only[ado,bhU] at bz0;linarith only[bz0])
    (by simp only[ado,bde] at bz1;linarith only[bz1])
    (by simp only[ado,bNS] at flat;linarith only[flat]) htau0 markCount
    (by clear*-hiGap;unfold gapMax at hiGap;omega) geo tauLe hn1 hn3 hthi wideGeo ev47 hSh GA hr_le hNoDirect
  exact cQl.uzB hq f wfLo wfHi height den red cap ev38 ones S P Az native gap
   (cQl.uzX (marks:=false) hq f wfLo height cap den red pass)
 | twoFirst bj0 xj0=>exact(iGX hn0 hn1 hE hf hr hSh hNoDirect bj0 xj0).elim
 | twoDeep bd0 bd1 bd2 bd3 xd0 xd8 cover81=>
  obtain ⟨marks80,nwu⟩:=cover81
  have nd81:4000000*t+6291243*n₀+3002490*n₁+113582*F<=3936928*n₃+283376*E+1003588*tau+1055090316927:=by
   linarith only[hr,hNoDirect]
  have em:E<=F:=by
   have hh:=Finset.card_le_card (show uiB f⊆uhD f from Finset.inter_subset_left)
   exact Int.ofNat_le.mpr (marks80.trans hh)
  have hM:0<=((aaK.clearTail f).card:ℤ):=Int.natCast_nonneg _
  by_cases ghigh:72501<=gapMax
  ·have pass:dvj.an8 f den.natDegree false:=
    dvj.paid (t:=t) (n₀:=n₀) (n₁:=n₁) (n₃:=n₃) (E:=E) (f:=F) (r₄:=r₄) (tau:=tau) (M:=(aaK.clearTail f).card) q hq
     hr hM hn0 hn3 hE hr_le nd81 (by simp only[ado,bhS] at bd2;linarith only[bd2]) (by simp only[ado,bhT] at bd3;linarith only[bd3]) (by simp only[ado,a8X] at xd0;linarith only[xd0]) (by clear*-ghigh;unfold gapMax at ghigh;omega) hfhi em nwu
   exact dvj.uzB hq f wfLo wfHi height den red cap ev38 ones S P Az native gap
    (dvj.uzX (marks:=false) hq f wfLo height cap den red marks80 pass)
  have gsm (z:Fld)(hz:z∈S):G_val f.WF f.k (Az z)<=72500:=(realGap z hz).trans (by omega)
  by_cases hsmall:F<=12500
  ·have pass:cOn.an8 f den.natDegree false:=
    cOn.paid (t:=t) (n₀:=n₀) (n₁:=n₁) (n₃:=n₃) (E:=E) (f:=F) (r₄:=r₄) (tau:=tau) (M:=(aaK.clearTail f).card) q hq
     hr hM hn0 hn3 hr hr_le hthi nd81 (by simp only[ado,bmx] at bd1;linarith only[bd1]) (by simp only[ado,bhT] at bd3;linarith only[bd3]) hsmall em nwu
   exact cOn.uzB hq f wfLo wfHi height den red cap ev38 ones S P Az native gsm hsmall
    (cOn.uzX (marks:=false) hq f wfLo height cap den red marks80 pass)
  have pass:cPb.an8 f den.natDegree false:=
   cPb.paid (t:=t) (n₀:=n₀) (n₁:=n₁) (n₃:=n₃) (E:=E) (f:=F) (r₄:=r₄) (tau:=tau) (M:=(aaK.clearTail f).card) q hq
    hr hM hn0 hn3 hE hr tauLe hr_le nd81 (by simp only[ado,bmw] at bd0;linarith only[bd0]) (by simp only[ado,bhT] at bd3;linarith only[bd3]) (by clear*-hsmall;omega) hfhi nwu
  exact cPb.uzB hq f wfLo wfHi height den red cap ev38 ones S P Az native gsm hfhi
   (cPb.uzX (marks:=false) hq f wfLo height cap den red marks80 pass)
end ProximityPrize.SubmissionBinaryLower.ufn
end
section ProofsBetaClose62
section UnitBetaResult60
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
open ucb ucg udD udj ucZ Fa ucK Ef
local notation "K" => BinaryIRSProfile.Field
def dyC(D:kA):Prop:=
 ∀ i,D.k i=2->1<=(D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i)->
  2<=(D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i) \/
  2<=(D.gj 1).rootMultiplicity (BinaryIRSProfile.domain i)
theorem iVM(F:aqF data)(T:Lab data g)
 (c:g^4=jF.coeff 1)(G:aJM D p q r){J J₄:Finset I}
 (M:bBa F J J₄)(large:2<=T.j):dyC D:=by
 intro i hk ha
 have site:=aGj F T c G M i
 unfold sample at site
 have hy:=site.node (M.cap i)
 have info:=cVg F T c G.qNonzero (uh4 i) (by
  intro ht
  rw[cTT,(dsn i).2,Nat.cast_one]
  exact(hy.trans (if_pos ht)).symm)
 have te:=info.floor.secondEven large
 have ht:=site.intt
 have hm:=site.mid hk.ge
 rw[b93,caa D G.middle] at ht
 rw[caa D G.middle] at hm
 by_cases h:2<=(D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i)
 ·exact Or.inl h
 refine Or.inr (dr2 i G.middle ?_)
 change 1<=cbW D i
 unfold byG at ht
 clear*-te ht hm hy ha h
 split_ifs at hy<;>omega
theorem ihm{u₀ u₁:I->Fld}{q:ℕ}{f:Model u₀ u₁ q}{x:Fld}{P:Fld[X]}{Az:Finset I}
 (d:Hz f x P Az)(bn:d.D.gj 1≠0)(cover:dyC d.D)(uncapped:(uhD f).card<45000):
 tM f<=(uiB f).card:=by
 have full:uhD f=umK f:=by
  apply Finset.eq_of_subset_of_card_le u2y
  rw[u2x] at uncapped ⊢
  omega
 rw[uiB,full,umK,Ef.uss d]
 apply Finset.card_le_card
 intro i hi
 obtain⟨hk,hex⟩:=(Finset.mem_filter.mp hi).2
 have v:i∈ujU d.D:=by rw[urY];exact hi
 have ha:1<=(d.D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i):=
  (rootMultiplicity_pos d.D.GV).mpr (Finset.mem_filter.mp v).2.2
 have hd:i∈PB f:=by
  rcases cover i hk ha with a|b
  ·exact fxF d i (by rw[<-d.orders];exact hk) ((d.slopeFibre i).mp hex) a
  exact fxG d i hk bn ha b
 exact Finset.mem_inter.mpr ⟨Finset.mem_union_left _ hd,hd⟩
inductive cr6 (cov:Prop)(order:ℕ)(W n0 n1 v den E i m:ℤ):Prop
 | one (ord:order=0)(paid:ado bGg 4001610 1000 W n0 n1 v den E i m)(boosted:ado bys 4017610 1000 W n0 n1 v den E i m)(xo0:ado bmY 4200000 0 W n0 n1 v den E i m)(xo2:ado btb 4200001 0 W n0 n1 v den E i m)(xo4:ado bmZ 5224448 0 W n0 n1 v den E i m)
 | twoZero (ord:order=1)(flat:ado bNS 4006410 1000 W n0 n1 v den E i m)(bz0:ado bhU 4199997 0 W n0 n1 v den E i m)(bz1:ado bde 4200000 0 W n0 n1 v den E i m)
 | twoFirst (ord:order=1)(bj0:ado a9q 4200003 0 W n0 n1 v den E i m)(xj0:ado bdQ 4199998 0 W n0 n1 v den E i m)
 | twoDeep (ord:order=1)(bd0:ado bmw 3999978 0 W n0 n1 v den E i m)(bd1:ado bmx 3999979 0 W n0 n1 v den E i m)(bd2:ado bhS 3999980 0 W n0 n1 v den E i m)(bd3:ado bhT 3999979 0 W n0 n1 v den E i m)(xd0:ado a8X 3999978 0 W n0 n1 v den E i m)
  (xd8:ado bhN 3999989 0 W n0 n1 v den E i m)(hc:cov)
theorem iou(F:aqF data)(G:aJM D p q r){J J₄:Finset I}
 (M:bBa F J J₄)(p0:S.P0=0)(m21:S.M21≠0)(aot:F.j<=1):
 cr6 (dyC D/\deep81 (aEP D) D.n0 D.n1 D.n3 (denominator (D.gj 2)).natDegree (ujU D).card (nodal81 D).card) F.j (aEP D) D.n0 D.n1 D.n3 (denominator (D.gj 2)).natDegree (ujU D).card J.card J₄.card:=by
 obtain⟨g,c,_⟩:=data.rootK_form
 obtain⟨T⟩:=apX (alpha data) (ea7 data g)
 obtain⟨A,R,H,Y₀,S₀,U,C,B,bnd,uc,_,invoice⟩:=fEu F T c G M p0 m21
 have lev:level F T=5:=by simp only[level,ite_eq_right (by omega:¬2<=F.j)]
 by_cases one:F.j=0
 ·have ord:(F.order:ℤ)=1:=by rw[aqF.order,one];rfl
  apply cr6.one one
  ·apply ii7 bnd uc
   apply invoice
   intro k a H ρ τ y t φ i m s dv Bk info _
   rw[ord] at dv ⊢
   rw[lev] at s
   exact jdD trivial s dv Bk.1 info
  ·apply ibC bnd uc
   apply invoice
   intro k a H ρ τ y t φ i m s dv Bk info _
   rw[ord] at dv ⊢
   rw[lev] at s
   exact iuk trivial s dv Bk.1 info
  ·apply iU5 bnd uc
   apply invoice
   intro k a H ρ τ y t φ i m s dv Bk info _
   rw[ord] at dv ⊢
   rw[lev] at s
   exact iU2 trivial s dv Bk.1 info
  ·apply iU6 bnd uc
   apply invoice
   intro k a H ρ τ y t φ i m s dv Bk info _
   rw[ord] at dv ⊢
   rw[lev] at s
   exact iU3 trivial s dv Bk.1 info
  ·apply iU7 bnd uc
   apply invoice
   intro k a H ρ τ y t φ i m s dv Bk info _
   rw[ord] at dv ⊢
   rw[lev] at s
   exact iU4 trivial s dv Bk.1 info
 have two:F.j=1:=by omega
 have ord:(F.order:ℤ)=2:=by rw[aqF.order,two];rfl
 rcases(show T.j=0\/T.j=1\/2<=T.j by omega) with z|o|large
 ·apply cr6.twoZero two
  ·apply ibW bnd uc
   apply invoice
   intro k a H ρ τ y t φ i m s dv Bk info _
   rw[ord] at dv ⊢
   rw[lev] at s
   exact iCn z s dv Bk.1 info
  ·apply iK8 bnd uc
   apply invoice
   intro k a H ρ τ y t φ i m s dv Bk info _
   rw[ord] at dv ⊢
   rw[lev] at s
   exact iKY z s dv Bk.1 info
  ·apply iK9 bnd uc
   apply invoice
   intro k a H ρ τ y t φ i m s dv Bk info _
   rw[ord] at dv ⊢
   rw[lev] at s
   exact iKZ z s dv Bk.1 info
 ·apply cr6.twoFirst two
  ·apply i4y bnd uc
   apply invoice
   intro k a H ρ τ y t φ i m s dv Bk info _
   rw[ord] at dv ⊢
   rw[lev] at s
   exact i4x o s dv Bk.1 info
  ·apply i4G bnd uc
   apply invoice
   intro k a H ρ τ y t φ i m s dv Bk info _
   rw[ord] at dv ⊢
   rw[lev] at s
   exact i4F o s dv Bk.1 info
 ·apply cr6.twoDeep two
  ·apply iK0 bnd uc
   apply invoice
   intro k a H ρ τ y t φ i m s dv Bk info _
   rw[ord] at dv ⊢
   rw[lev] at s
   exact iKQ large s dv Bk.1 info
  ·apply iK1 bnd uc
   apply invoice
   intro k a H ρ τ y t φ i m s dv Bk info _
   rw[ord] at dv ⊢
   rw[lev] at s
   exact iKR large s dv Bk.1 info
  ·apply iK2 bnd uc
   apply invoice
   intro k a H ρ τ y t φ i m s dv Bk info _
   rw[ord] at dv ⊢
   rw[lev] at s
   exact iKS large s dv Bk.1 info
  ·apply iK3 bnd uc
   apply invoice
   intro k a H ρ τ y t φ i m s dv Bk info _
   rw[ord] at dv ⊢
   rw[lev] at s
   exact iKT large s dv Bk.1 info
  ·apply iLm bnd uc
   apply invoice
   intro k a H ρ τ y t φ i m s dv Bk info _
   rw[ord] at dv ⊢
   rw[lev] at s
   exact iLk large s dv Bk.1 info
  ·apply iDO bnd uc
   apply invoice
   intro k a H ρ τ y t φ i m s dv Bk info _
   rw[ord] at dv ⊢
   rw[lev] at s
   exact iDN large s dv Bk.1 info
  ·exact ⟨iVM F T c G M large,deepPrice81 F T c G M p0 m21 two large⟩
theorem maz(F:aqF data)(D₁:Lab data g)
 (c:g^4=jF.coeff 1)(G:aJM D p q r){J J₄:Finset I}
 (M:bBa F J J₄)(p0:S.P0=0)(m21:S.M21≠0)(five:F.j=5)(three:level F D₁=3):
 tK.paid uka 4131756 (aEP D) D.n0 D.n1 D.n3
   (denominator (D.gj 2)).natDegree (ujU D).card J.card J₄.card:=by
 obtain⟨hsa,hsr,hsτ,hsy,hso⟩:=b90 data
 let s:=uoo data
 have he:8*(data.e.natDegree:ℤ)<=(data.source.natDegree:ℤ):=by
  have:=data.degree_source
  clear*-this;omega
 have bnd:Pl (aEP D) (D.gj 2).natDegree (jO data.R)
  (∑ x∈s,aOT D x) (∑ x∈s,amX data x) data.source.natDegree data.e.natDegree
  (∑ x∈s,max 0 (agn data x-(F.order:ℤ))) (∑ x∈s,aA0 F D₁ x):=
  ⟨uAiR data G M.cap,(dr9 data G p0 m21).1,hsy,he,hIv F,
   Int.natCast_nonneg _,cVm F D₁ c G.qNonzero,dr8 data G⟩
 have levelEq:(F.order:ℤ)=32:=by rw[aqF.order,five];rfl
 let b:=bI4
 let w:=uka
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
   cost (uh4 i)+w.node (D.k i)+(w.i*HO J i+w.m*HO J₄ i)+2808163*amX data (uh4 i):=
  i93 (aGj F D₁ c G M i) (M.cap i) levelEq (F.u45 _) three (by
   obtain⟨_,_,_,_,_,_,_,h⟩:=cpD data i ((M.cap i).trans (by decide))
     G.middle G.qNonzero G.pSquare G.qSquare G.rSquare
   rw[b93,cNk,b9T,caa D G.middle]
   exact h)
 have hext (x:L)(hx:x∈ext):w.den*(ajn D x%2)<=cost x:=by
  have hout:aG5 x:=fun i hi=>
   (Finset.mem_sdiff.mp hx).2 (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,hi⟩)
  obtain⟨_,_,_,_,raw72⟩:=dsv data G.middle G.qNonzero
   G.pSquare G.qSquare G.rSquare x hout
  have OY:aAa (ajn D x) (aOT D x) (axB data x) (agn data x):=by
   rw[cNg D G.middle x hout]
   exact raw72
  exact l8t (outside F D₁ c G x hout) levelEq (F.u45 x) three OY (iqr G x hout)
 have hn:=Finset.sum_le_sum (s:=(Finset.univ:Finset I)) (fun i _=>hnode i)
 have hx:=Finset.sum_le_sum (s:=ext) hext
 have hp:(∑ i:I,(w.i*HO J i+w.m*HO J₄ i))=w.i*J.card+w.m*J₄.card:=by
  rw[Finset.sum_add_distrib,<-Finset.mul_sum,<-Finset.mul_sum,bdj,bdj]
 have hyMark:(∑ i:I,2808163*amX data (uh4 i))=
   2808163*∑ i:I,amX data (uh4 i):=by rw[Finset.mul_sum]
 have all:
    (∑ x∈s,w.den*(ajn D x%2))+w.e*(ujU D).card<=
    (∑ x∈s,cost x)+(w.z*D.n0+w.o*D.n1-w.v*D.n3)+(w.i*J.card+w.m*J₄.card)+
     2808163*(∑ i:I,amX data (uh4 i)):=by
  rw[<-hs_union,Finset.sum_union hdisj,Finset.sum_union hdisj,Finset.sum_map,Finset.sum_map]
  rw[Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
   Finset.sum_add_distrib,hp,hyMark,cvW,cuP D M.cap] at hn
  linarith only[hn,hx]
 unfold s at all
 rw[<-Finset.mul_sum,hso] at all
 simp only[cost,KP.eval,Finset.sum_add_distrib,Finset.sum_sub_distrib,<-Finset.mul_sum] at all
 rw[hsa,hsr,hsτ] at all
 have sr:=ek8 F
 rw[show F.order=32 from by unfold aqF.order;rw[five];rfl] at sr
 have srcGap:8*(data.e.natDegree:ℤ)+128<=data.source.natDegree:=by exact_mod_cast sr
 exact i5V bnd (lZm F five) srcGap all
end
section
section
def other(D:kA):Prop:=
 286390*1000000<=1000000*aEP D+2284487*(D.n0:ℤ)+1142110*(D.n1:ℤ)-
  1125920*(D.n3:ℤ)-108072*((denominator (D.gj 2)).natDegree:ℤ)
private theorem leJ(F:aqF data)(h:6<=F.j):(64:ℤ)∣(F.order:ℤ):=by
 have hh:64∣F.order:=by unfold aqF.order;exact pow_dvd_pow 2 h
 exact_mod_cast hh
theorem choose(F:aqF data)(G:aJM D p q r){J J₄:Finset I}
 (M:bBa F J J₄)(p0:S.P0=0)(m21:S.M21≠0)(no:¬other D):
 ghR (aEP D) D.n0 D.n1 D.n3 (denominator (D.gj 2)).natDegree (ujU D).card /\
 ((F.j<=2/\((tK.paid ulU 3997610
   (aEP D) D.n0 D.n1 D.n3 (denominator (D.gj 2)).natDegree
    (ujU D).card J.card J₄.card /\
    (F.j=2->fIM (aEP D) D.n0 D.n1 D.n3 (denominator (D.gj 2)).natDegree (ujU D).card J.card J₄.card) /\
    (F.j<=1->cr6 (dyC D/\deep81 (aEP D) D.n0 D.n1 D.n3 (denominator (D.gj 2)).natDegree (ujU D).card (nodal81 D).card) F.j (aEP D) D.n0 D.n1 D.n3 (denominator (D.gj 2)).natDegree (ujU D).card J.card J₄.card)) \/
   a9z
   (aEP D) D.n0 D.n1 D.n3 (denominator (D.gj 2)).natDegree
    (ujU D).card J.card J₄.card)) \/
 (¬F.j<=2/\(tK.paid arx 4111615
   (aEP D) D.n0 D.n1 D.n3 (denominator (D.gj 2)).natDegree
    (ujU D).card J.card J₄.card \/
   tK.paid uka 4131756
   (aEP D) D.n0 D.n1 D.n3 (denominator (D.gj 2)).natDegree
    (ujU D).card J.card J₄.card))):=by
 obtain⟨g,c,_⟩:=data.rootK_form
 obtain⟨T⟩:=apX (alpha data) (ea7 data g)
 let A₁:ℤ:=(D.gj 2).natDegree
 obtain⟨R₁,H₁,Y₁,s₁,U₁,C₁,B₁,b₁,sourceGap,avK⟩:=lhe F T c G M p0 m21
 have invoice₁:∀ (p:KP)(r:tK),uik p r F.order (level F T)->
    r.total (p.eval (8*A₁+20*R₁-8*(262144+U₁)) H₁ A₁ Y₁ (262144+U₁) C₁ B₁) D.n0 D.n1 D.n3
     (denominator (D.gj 2)).natDegree (ujU D).card J.card J₄.card:=
   fun p r h=>avK p r (fun x dv _ _ _=>h x dv)
 refine⟨ioX b₁ (fz8 data G p0 m21) avK,?_⟩
 by_cases sm:F.j<=1
 ·left
  have h:(F.order:ℤ)=1\/(F.order:ℤ)=2:=by
   unfold aqF.order
   interval_cases F.j<;>decide
  refine⟨by omega,?_⟩
  left
  refine⟨?_,(fun h=>by omega),iou F G M p0 m21⟩
  exact mar b₁ (fun p r g=>avK p r (fun x dv OY i _=>g x dv OY.1 i)) h (by simp only[level,ite_eq_right (by omega:¬2<=F.j)])
 have cap:level F T<=4:=by rw[level,ite_eq_left (by omega:2<=F.j)];exact T.cap
 by_cases four:F.j=2
 ·left
  have h:(F.order:ℤ)=4:=by rw[aqF.order,four];rfl
  refine⟨by omega,?_⟩
  have invoice9:∀ (p:KP)(r:tK),aSs p r F.order (level F T)->
    r.total (p.eval (8*A₁+20*R₁-8*(262144+U₁)) H₁ A₁ Y₁ (262144+U₁) C₁ B₁) D.n0 D.n1 D.n3
     (denominator (D.gj 2)).natDegree (ujU D).card J.card J₄.card:=
    fun p r h=>avK p r (fun x dv _ aot _=>h x dv (by simpa [level,four] using aot))
  by_cases active:level F T<=2
  ·right
   rcases b₁.alt with h0|h1
   ·by_cases ll:level F T=0
    ·exact jR6 b₁ invoice9 h ll h0
    exact jR7 b₁ invoice9 h (by omega) h0
   by_cases ll:level F T=0
   ·exact jR2 b₁ invoice9 h ll h1
   exact jaq b₁ invoice9 h (by omega) h1
  left
  refine⟨?_,(fun _=>isd F T c G M p0 m21 h (by omega)),(fun h=>by omega)⟩
  rcases b₁.alt with h0|h1
  ·exact bbT b₁ invoice₁ h (by omega) h0
  exact coW b₁ invoice₁ h (by omega) h1
 have notSmall:¬F.j<=2:=by omega
 right
 refine⟨notSmall,?_⟩
 obtain⟨A,R,H,Y₀,s,U,C₀,B,b,invoice⟩:=iDz F T c G M p0 m21
 have div8:(8:ℤ)∣(F.order:ℤ):=by
  have dd:8∣F.order:=by unfold aqF.order;exact pow_dvd_pow 2 (by omega:3<=F.j)
  exact_mod_cast dd
 by_cases z:level F T=0
 ·left;exact maY b invoice div8 z
 by_cases one:level F T=1
 ·left;exact maZ b invoice div8 one
 by_cases two:level F T=2
 ·left;exact ma0 b invoice (if j3:F.j=3 then Or.inl (by rw[aqF.order,j3];rfl) else Or.inr (by have dd:16∣F.order:=(by unfold aqF.order;exact pow_dvd_pow 2 (by omega:4<=F.j));exact_mod_cast dd)) two
 by_cases aaD:F.j=3
 ·have h:(F.order:ℤ)=8:=by rw[aqF.order,aaD];rfl
  left;exact maO b invoice h (by omega)
 by_cases lev:F.j=4
 ·have h:(F.order:ℤ)=16:=by rw[aqF.order,lev];rfl
  left;exact maM b invoice h (by omega)
 right
 by_cases five:F.j=5
 ·by_cases u:level F T=3
  ·exact maz F T c G M p0 m21 five u
  have h:(F.order:ℤ)=32:=by rw[aqF.order,five];rfl
  exact maN b₁ (fun p r h=>avK p r (fun x dv OY _ _=>h x dv OY)) h (by omega) (by rw[h] at sourceGap;exact sourceGap)
 refine iHT (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) no ?_
 by_cases EV:8<=F.j
 ·exact iqt F T c G M p0 m21 EV (by omega)
 exact sourceMid81 F T c G M p0 m21 (by omega) (by omega) (by omega)
end
end
end ProximityPrize.SubmissionBinaryLower.ufn.Nq
end UnitBetaResult60
section UnitBetaClose62
section
namespace ProximityPrize.SubmissionBinaryLower.ufn
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY)
open Fa ucZ ucK lY ubQ
open ucb LG sY
open udD (G_val)
open udj (three)
open ucg (count ueQ)
open Ef (tM)
open BetaKernel.aBJ
open scoped Classical
set_option maxRecDepth 6500
set_option maxHeartbeats 1950000
local notation "Fld" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private theorem mjX{u₀ u₁:I->Fld}{q:ℕ}
  (f:Model u₀ u₁ q)(den:Fld[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) den):
  (den.natDegree:ℤ)<=(f.WF:ℤ)-5242874:=by
 have part:=ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red
 have w:=part.2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)<=f.WF at w
 omega
private theorem ftH{D:kA}{p Q r:Fld[X]}
  (G:aJM D p Q r)(T:Finset I)(wf:D.W_F<=5634299+T.card)
  (ht:∀ i∈T,1<=Q.rootMultiplicity (BinaryIRSProfile.domain i))
  (J:Finset I)(sep:Disjoint J T)(b:ℕ)
  (many:∀ i∈J,b<=Q.rootMultiplicity (BinaryIRSProfile.domain i)):J.card*b<=1440000:=by
 have dtx:=uj9 Q ((J∪T).map BinaryIRSProfile.domain)
 rw[Finset.sum_map,Finset.sum_union sep] at dtx
 have low:=Finset.sum_le_sum (s:=J) (fun i hi=>many i hi)
 have high:=Finset.sum_le_sum (s:=T) (fun i hi=>ht i hi)
 rw[Finset.sum_const,nsmul_eq_mul] at low high
 have points:=le_trans (Nat.add_le_add low high) dtx
 simp only[Nat.cast_id,mul_one] at points
 have nRs:2*Q.natDegree<=(D.gj 2).natDegree+(D.gj 1).natDegree:=by
  rw[<- natDegree_pow,G.qSquare]
  exact(natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans natDegree_mul_le)
 have f2:=D.uh3 2
 have f1:=D.uh3 1
 change (D.gj 2).natDegree<=D.W_F+1-5242875 at f2
 change (D.gj 1).natDegree<=D.W_F+1-3145725 at f1
 omega
private def ehb:Nq.tK:=⟨8952820,4475430,4446075,448826,239696,0,732352⟩
private def fxQ:Nq.tK:=⟨6291243,3002490,3936928,1003588,113582,283376,449342⟩
private theorem mll{w n₀ n₁ n₃ tau E f r:ℤ}
 (hn:0<=n₀)(hm:0<=n₁)(cap:n₃<=99880)(he:0<=E)(hf:0<=f)(hr:0<=r)
 (aIp:w<=434716)(geo:2097176+E+16*n₃<=8*w+12*n₀+7*n₁)
 (paid:Nq.tK.paid Nq.arx 4111615 w n₀ n₁ n₃ tau E f r \/
       Nq.tK.paid Nq.uka 4131756 w n₀ n₁ n₃ tau E f r):
 (tau<=266792/\Nq.tK.paid Nq.arx 4111615 w n₀ n₁ n₃ tau E f r) \/
 Nq.tK.paid Nq.uka 4131756 w n₀ n₁ n₃ tau E f r:=by
 rcases paid with h|h
 ·by_cases small:tau<=266792
  ·exact Or.inl ⟨small,h⟩
  right
  simp only[Nq.tK.paid,Nq.arx,Nq.uka] at h ⊢
  omega
 ·exact Or.inr h
theorem ia2{u₀ u₁:I->Fld}{q:ℕ}(f:Model u₀ u₁ q)
 {J J₄:Finset I}(sub:J⊆umK f)(sub₄:J₄⊆utI f)(small:(uhD f).card<45000):
 J.card<=(uhD f).card/\J₄.card<=(uh6 f).card:=by
 have eq:(uhD f).card=(umK f).card:=by
  rw[u2x] at small ⊢
  omega
 have subT:utI f⊆umK f:=fun i hi=>
  Finset.mem_union_right _ (Finset.mem_filter.mp hi).1
 have jcl:(utI f).card<=45000:=(Finset.card_le_card subT).trans
  (eq ▸ Nat.le_of_lt small)
 have c:=hWE (f:=f)
 rw[min_eq_right jcl] at c
 exact⟨(Finset.card_le_card sub).trans eq.ge,(Finset.card_le_card sub₄).trans c⟩
theorem fJm{u₀ u₁:I->Fld}{q:ℕ}{f:Model u₀ u₁ q}
 {x:Fld}{P:Fld[X]}{Az:Finset I}(d:Hz f x P Az):
 (umK f).card<=count f.k 1+tM f:=by
 have side₂:(PB f).card<=Ef.HV d.D:=by
  apply Finset.card_le_card
  intro i hi
  obtain⟨hk,he,_⟩:=ukj.mp hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
   d.orders.symm ▸ hk,(d.slopeFibre i).mpr he⟩
 have side₁:(aWN f).card<=count f.k 1:=by
  apply Finset.card_le_card
  intro i hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(uir.mp hi).1⟩
 have joined:(umK f).card<=(PB f).card+(aWN f).card:=
  Finset.card_union_le _ _
 rw[<-Ef.uss d] at side₂
 omega
theorem enD{u₀ u₁:I->Fld}{q:ℕ}{f:Model u₀ u₁ q}
 {x:Fld}{P:Fld[X]}{Az:Finset I}(d:Hz f x P Az):
 (uhD f).card<=count f.k 1+tM f:=by
 exact(Finset.card_le_card (u2y (f:=f))).trans (fJm d)
theorem fAi{u₀ u₁:I->Fld}{q:ℕ}(f:Model u₀ u₁ q):
 (uh6 f).card<=count f.k 1:=by
 apply Finset.card_le_card
 intro i hi
 have ho:i∈aWN f:=(Finset.mem_filter.mp (Finset.mem_inter.mp hi).2).1
 exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(uir.mp ho).1⟩
set_option maxHeartbeats 6500000 in
theorem liS{u₀ u₁:I->Fld}{q:ℕ}(hq:q=1\/q=2)
  (f:Model u₀ u₁ q)
  (wfLo:5242874<=f.WF)(wfHi:f.WF<=5677590)(height:mixed q f.F<=42*q)
  (cap: ∀ i,f.k i<=3)
  (sh69:1000*(f.WF-5242874)+1278*(2*count f.k 0+count f.k 1)<=319555000+1210*count f.k 3)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=537680)
  (middle38:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=324779000+1145*count f.k 3)
  (ev38:tM f+3*(three f).card<=299640)
  (deriv:1000*(f.WF-5242874)+1360*(count f.k 0+count f.k 1)<337685001+1053*count f.k 3)
  (h01:count f.k 0+count f.k 1<=262535)
  (hEn3:tM f+(three f).card<=299640)
  (hn3:(three f).card<=99880)
  (den:Fld[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (S:Finset Fld)(P:Fld->Fld[X])(Az:Fld->Finset I)
  (native: ∀ z∈S,Nonempty (Hz f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
  {z:Fld}(d:Hz f z (P z) (Az z))
  (s:pX d.D)(p0:s.P0=0)(m21:s.M21≠0)
  {p Q r:Fld[X]}(data:alJ s p Q r)(G:aJM d.D p Q r)
  (btO:(denominator (d.D.gj 2)).natDegree=den.natDegree)(no:¬Nq.other d.D):
  PC u₀ u₁ q S P Az
   (5940000000000000000*q-500000000*q-acI q-acH q):=by
 have capD: ∀ i,d.D.k i<=3:=fun i=>d.orders.symm ▸ cap i
 have sc:=ueQ d cap
 have hwt:aEP d.D=(f.WF:ℤ)-5242874:=by
  unfold aEP;rw[d.weight]
 have hn0_eq:(d.D.n0:ℤ)=(count f.k 0:ℤ):=by exact_mod_cast sc.1
 have hn1_eq:(d.D.n1:ℤ)=(count f.k 1:ℤ):=by exact_mod_cast sc.2.1
 have hn3_eq:(d.D.n3:ℤ)=(count f.k 3:ℤ):=by exact_mod_cast sc.2.2.2
 have htau_le:(den.natDegree:ℤ)<=(f.WF:ℤ)-5242874:=mjX f den red
 have hthree_eq:(three f).card=count f.k 3:=rfl
 obtain⟨F⟩:=l57 data
 let threshold:=if F.j<=2 then 16 else 32
 let aW8 (U:Finset I):Finset I:=U.filter (fun i=>threshold<=Q.rootMultiplicity (BinaryIRSProfile.domain i))
 let J:=aW8 (umK f)
 let J₄:=aW8 (utI f)
 have threeQ (i:I)(hi:i∈three f):1<=Q.rootMultiplicity (BinaryIRSProfile.domain i):=by
  have k:d.D.k i=3:=by rw[d.orders];exact(Finset.mem_filter.mp hi).2
  obtain⟨_,_,_,_,row,high,_,_⟩:=cpD data i ((capD i).trans (by decide))
   G.middle G.qNonzero G.pSquare G.qSquare G.rSquare
  have y:=row.source_order
  have h:=high k
  have w:=row.wronskian_order
  clear*-y h w;split_ifs at y<;>omega
 have w:d.D.W_F<=5634299+(three f).card:=by
  rw[d.weight,hthree_eq]
  have u:=hn3;rw[hthree_eq] at u;clear*-deriv u;omega
 have budget (U:Finset I)(subU:U⊆umK f):
   (aW8 U).card<=(if F.j<=2 then 2 else 1)*min 45000 U.card:=by
  have sub:(aW8 U).card<=U.card:=Finset.card_le_card (Finset.filter_subset _ _)
  have sep:Disjoint (aW8 U) (three f):=by
   refine Finset.disjoint_left.mpr ?_
   intro i hi ht
   have k:f.k i=3:=(Finset.mem_filter.mp ht).2
   rcases Finset.mem_union.mp (subU (Finset.mem_filter.mp hi).1) with a|a
   ·exact(by decide:(2:ℕ)≠3) ((ukj.mp a).1.symm.trans k)
   exact(by decide:(1:ℕ)≠3) ((uir.mp a).1.symm.trans k)
  have few:=ftH G (three f) w threeQ (aW8 U) sep threshold (fun i h=>(Finset.mem_filter.mp h).2)
  unfold threshold at few
  clear*-few sub;split_ifs at *<;>omega
 have b1:J.card<=(if F.j<=2 then 2 else 1)*(uhD f).card:=by
  rw[u2x];exact budget _ (Finset.Subset.refl _)
 have b2:J₄.card<=(if F.j<=2 then 2 else 1)*(uh6 f).card:=
  (budget (utI f) (fun _ h=>Finset.mem_union_right _ (Finset.mem_filter.mp h).1)).trans
   (Nat.mul_le_mul_left _ hWE)
 have M:Nq.bBa F J J₄:=by
  refine⟨capD,d.primitiveFibre,?_,?_⟩
  ·intro i k b t
   refine Finset.mem_filter.mpr ⟨?_,t⟩
   rcases k with ⟨k,a⟩|⟨k,a⟩
   ·exact Finset.mem_union_right _ (hNT d i k G.middle a (by clear*-b;omega))
   ·exact Finset.mem_union_left _ (fxG d i k G.middle a b)
  exact fun i k a b t c=>Finset.mem_filter.mpr ⟨jmF d i k G.middle a b c,t⟩
 obtain⟨geo,raw⟩:=Nq.choose F G M p0 m21 no
 have exc:(ujU d.D).card=tM f:=by
  rw[urY,Ef.uss d]
  rfl
 rw[hwt,hn0_eq,hn1_eq,hn3_eq,btO,exc] at raw geo
 rcases raw with ⟨sm,raw⟩ | ⟨sm,raw⟩
 ·rcases raw with raw|raw
  ·obtain⟨raw,extraFour,extraEarly⟩:=raw
   have common:Nq.tK.paid fxQ 3997610 ((f.WF:ℤ)-5242874)
     (count f.k 0) (count f.k 1) (count f.k 3) den.natDegree (tM f)
     (uhD f).card (uh6 f).card:=by
    clear*-raw b1 b2 sm
    simp only[Nq.tK.paid,fxQ,Nq.ulU,ite_eq_left sm] at raw b1 b2 ⊢
    omega
   by_cases hG:((f.WF:ℤ)-5242874)+4*count f.k 0+2*count f.k 1-2*count f.k 3<=264963
   ·have noPay:1000000*((f.WF:ℤ)-5242874)+2284487*count f.k 0+1142110*count f.k 1-
       1125920*count f.k 3-108072*den.natDegree<=286389999999:=by
      unfold Nq.other at no
      rw[hwt,hn0_eq,hn1_eq,hn3_eq,btO] at no
      clear*-no
      omega
    have hszN:(uhD f).card<=45000:=by rw[u2x];exact min_le_left _ _
    have hsz:((uhD f).card:ℤ)<=45000:=by exact_mod_cast hszN
    have pay:b0c.an8 f den.natDegree false:=by
     have cJ:J.card<=2*(uhD f).card:=by simpa only[ite_eq_left sm] using b1
     have cJ₄:J₄.card<=2*(uh6 f).card:=by simpa only[ite_eq_left sm] using b2
     by_cases four:F.j=2
     ·obtain⟨bf1,bf2,bf3,bf4,bf5⟩:=extraFour four
      have hB4:393693*(count f.k 3:ℤ)+728414*tM f+1274872*den.natDegree+1048583378560<=4000000*((f.WF:ℤ)-5242874)+6717445*count f.k 0+3439292*count f.k 1+11358*(uhD f).card+44934*(uh6 f).card:=by
       simp only[Nq.ado,Nq.bsF] at bf4
       clear*-bf4 cJ cJ₄
       omega
      exact b0c.il9 q hq (by clear*-wfLo;omega) (by clear*-wfHi;omega) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by clear*-wfLo plane;omega) (by rw[<-hthree_eq];exact_mod_cast ev38) htau_le (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.ofNat_le.mpr (Finset.card_le_card Finset.inter_subset_left)) hsz (by clear*-wfLo middle38;omega) noPay hG common hB4 (by linarith only[geo.1]) (by simpa only[Nat.cast_add] using (Int.ofNat_le.mpr (enD d))) (by simp only[Nq.ado,Nq.bsD] at bf1;clear*-bf1 cJ cJ₄;omega) (by simp only[Nq.ado,Nq.bmy] at bf2;clear*-bf2 cJ cJ₄;omega)
     have small:F.j<=1:=by clear*-sm four;omega
     rcases extraEarly small with ⟨ord,paid,boosted,xo0,xo2,xo4⟩|⟨ord,flat,bz0,bz1⟩|⟨ord,bj0,xj0⟩|⟨ord,bd0,bd1,bd2,bd3,xd0,xd8,cov80⟩
     ·have hX1:3936928*(count f.k 3:ℤ)+271000*tM f+979588*den.natDegree+1053202355840<=4000250*((f.WF:ℤ)-5242874)+6291493*count f.k 0+3014740*count f.k 1+113582*(uhD f).card+449342*(uh6 f).card:=by
       simp only[Nq.ado,Nq.bys] at boosted
       clear*-boosted cJ cJ₄
       omega
      exact b0c.ip9 q hq (by clear*-wfLo;omega) (by clear*-wfHi;omega) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by clear*-wfLo plane;omega) (by rw[<-hthree_eq];exact_mod_cast ev38) htau_le (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.ofNat_le.mpr (Finset.card_le_card Finset.inter_subset_left)) hsz (by clear*-wfLo middle38;omega) noPay hG common hX1 (by linarith only[geo.1])
     ·have hB1:393693*(count f.k 3:ℤ)+38338*tM f+1689698*den.natDegree+1101014800000<=4000000*((f.WF:ℤ)-5242874)+7440737*count f.k 0+5727531*count f.k 1+215806*(uhD f).card+853750*(uh6 f).card:=by
       simp only[Nq.ado,Nq.bde] at bz1
       clear*-bz1 cJ cJ₄
       omega
      exact b0c.ima q hq (by clear*-wfLo;omega) (by clear*-wfHi;omega) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by clear*-wfLo plane;omega) (by rw[<-hthree_eq];exact_mod_cast ev38) htau_le (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.ofNat_le.mpr (Finset.card_le_card Finset.inter_subset_left)) hsz (by clear*-wfLo middle38;omega) noPay hG common hB1 (by linarith only[geo.1])
     ·have hB0:393693*(count f.k 3:ℤ)+728414*tM f+1782685*den.natDegree+1101015586432<=4000000*((f.WF:ℤ)-5242874)+7271588*count f.k 0+4827139*count f.k 1+11358*(uhD f).card+44934*(uh6 f).card:=by
       simp only[Nq.ado,Nq.a9q] at bj0
       clear*-bj0 cJ cJ₄
       omega
      exact b0c.paidLow76J1 q hq (by clear*-wfLo;omega) (by clear*-wfHi;omega) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by clear*-wfLo plane;omega) (by rw[<-hthree_eq];exact_mod_cast ev38) htau_le (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.ofNat_le.mpr (Finset.card_le_card Finset.inter_subset_left)) hsz (by clear*-wfLo middle38;omega) noPay hG common hB0 (Int.ofNat_le.mpr (fAi f)) (by linarith only[geo.1])
     ·have hB2:393693*(count f.k 3:ℤ)+728414*tM f+1906817*den.natDegree+1048580757120<=4000000*((f.WF:ℤ)-5242874)+6939399*count f.k 0+4130270*count f.k 1+215806*(uhD f).card+44934*(uh6 f).card:=by
       simp only[Nq.ado,Nq.bhS] at bd2
       clear*-bd2 cJ cJ₄
       omega
      exact b0c.il8 q hq (by clear*-wfLo;omega) (by clear*-wfHi;omega) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by clear*-wfLo plane;omega) (by rw[<-hthree_eq];exact_mod_cast ev38) htau_le (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.ofNat_le.mpr (Finset.card_le_card Finset.inter_subset_left)) hsz (by clear*-wfLo middle38;omega) noPay hG common hB2 (by linarith only[geo.1]) (by simp only[Nq.ado,Nq.a8X] at xd0;clear*-xd0 cJ cJ₄;omega) (by simpa only[Nat.cast_add] using (Int.ofNat_le.mpr (enD d)))
    have gap' (y:Fld)(hy:y∈S):G_val f.WF f.k (Az y)<30001:=by
      obtain⟨e⟩:=native y hy
      have many:ueX.GJ<=(Az y).card:=(by decide:ueX.GJ<=ubx.A).trans (e.fitSet ▸ e.D.hAz_card)
      have jS:=Nq.iMV e cap many
      clear*-jS hG
      omega
    exact b0c.uzB hq f wfLo wfHi height den red cap ev38 (by clear*-h01;omega)
      S P Az native gap' (b0c.uzX hq f wfLo height cap den red pay)
   have hsites:2*(tM f:ℤ)<=(f.WF:ℤ)-5242874+den.natDegree:=by
    have site:=Nq.fz8 data G p0 m21
    rw[btO,exc] at site
    have alW:=d.D.uh3 2
    change (d.D.gj 2).natDegree<=d.D.W_F+1-5242875 at alW
    rw[d.weight] at alW
    clear*-site alW wfLo
    omega
   have noPay:1000000*((f.WF:ℤ)-5242874)+2284487*count f.k 0+1142110*count f.k 1<=
       1125920*count f.k 3+108072*den.natDegree+286389999999:=by
    unfold Nq.other at no
    rw[hwt,hn0_eq,hn1_eq,hn3_eq,btO] at no
    clear*-no
    omega
   have hmarks:((uhD f).card:ℤ)<=(count f.k 1:ℤ)+tM f:=by
    have aux:=Int.ofNat_le.mpr (enD d)
    simpa only[Nat.cast_add] using aux
   have GW:((uh6 f).card:ℤ)<=count f.k 1:=Int.ofNat_le.mpr (fAi f)
   have hszN:(uhD f).card<=45000:=by rw[u2x];exact min_le_left _ _
   have hsz:((uhD f).card:ℤ)<=45000:=Int.ofNat_le.mpr hszN
   by_cases uncapped:(uhD f).card<45000
   ·have msub:J⊆umK f:=Finset.filter_subset _ _
    have msub₄:J₄⊆utI f:=Finset.filter_subset _ _
    obtain⟨hJ,hJ₄⟩:=ia2 f msub msub₄ uncapped
    by_cases four:F.j=2
    ·obtain⟨bf1,bf2,bf3,bf4,bf5⟩:=extraFour four
     have hbf1:6278625*(count f.k 3:ℤ)+38338*tM f+1665095*den.natDegree+1048583902848<=4000000*((f.WF:ℤ)-5242874)+6775088*count f.k 0+3406567*count f.k 1+107903*(uhD f).card+426875*(uh6 f).card:=by
      simp only[Nq.ado,Nq.bsD] at bf1
      clear*-bf1 hJ hJ₄
      omega
     have hbf2:7480163*(count f.k 3:ℤ)+728414*tM f+100359*den.natDegree+1048584689280<=4000000*((f.WF:ℤ)-5242874)+5302395*count f.k 0+1968391*count f.k 1+107903*(uhD f).card+426875*(uh6 f).card:=by
      simp only[Nq.ado,Nq.bmy] at bf2
      clear*-bf2 hJ hJ₄
      omega
     have hbf3:6071933*(count f.k 3:ℤ)+728414*tM f+1906817*den.natDegree+1048584164992<=4000000*((f.WF:ℤ)-5242874)+7072859*count f.k 0+3725355*count f.k 1+107903*(uhD f).card+426875*(uh6 f).card:=by
      simp only[Nq.ado,Nq.bsE] at bf3
      clear*-bf3 hJ hJ₄
      omega
     have hbf4:393693*(count f.k 3:ℤ)+728414*tM f+1274872*den.natDegree+1048583378560<=4000000*((f.WF:ℤ)-5242874)+6717445*count f.k 0+3439292*count f.k 1+5679*(uhD f).card+22467*(uh6 f).card:=by
      simp only[Nq.ado,Nq.bsF] at bf4
      clear*-bf4 hJ hJ₄
      omega
     have hbf5:393693*(count f.k 3:ℤ)+728414*tM f+886468*den.natDegree+1101014800000<=4000000*((f.WF:ℤ)-5242874)+6042284*count f.k 0+3540920*count f.k 1+107903*(uhD f).card+426875*(uh6 f).card:=by
      simp only[Nq.ado,Nq.bzg] at bf5
      clear*-bf5 hJ hJ₄
      omega
     exact iif hq f wfLo wfHi height cap ev38 (by clear*-h01;omega) den red
       S P Az native gap noPay (by linarith only[geo.1]) hsites hmarks GW hbf1 hbf2 hbf3 hbf4 hbf5 (by clear*-hG;omega)
    have small:F.j<=1:=by clear*-sm four;omega
    have rawEarly:=extraEarly small
    have aot:cq7 (tM f<=(uiB f).card/\Nq.deep81 ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) den.natDegree (tM f) (aaK.clearTail f).card) ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1)
      (count f.k 3) den.natDegree (tM f) (uhD f).card (uh6 f).card:=by
     rcases rawEarly with ⟨ord,paid,boosted,xo0,xo2,xo4⟩|⟨ord,flat,bz0,bz1⟩|⟨ord,bj0,xj0⟩|⟨ord,bd0,bd1,bd2,bd3,xd0,xd8,cov80⟩
     ·apply cq7.one
      ·simp only[Nq.ado,Nq.bGg] at paid ⊢
       clear*-paid hJ hJ₄;omega
      ·simp only[Nq.ado,Nq.bys] at boosted ⊢
       clear*-boosted hJ hJ₄;omega
      ·simp only[Nq.ado,Nq.bmY] at xo0 ⊢
       clear*-xo0 hJ hJ₄;omega
      ·simp only[Nq.ado,Nq.btb] at xo2 ⊢
       clear*-xo2 hJ hJ₄;omega
      ·simp only[Nq.ado,Nq.bmZ] at xo4 ⊢
       clear*-xo4 hJ hJ₄;omega
     ·apply cq7.twoZero
      ·simp only[Nq.ado,Nq.bNS] at flat ⊢
       clear*-flat hJ hJ₄;omega
      ·simp only[Nq.ado,Nq.bhU] at bz0 ⊢
       clear*-bz0 hJ hJ₄;omega
      ·simp only[Nq.ado,Nq.bde] at bz1 ⊢
       clear*-bz1 hJ hJ₄;omega
     ·apply cq7.twoFirst
      ·simp only[Nq.ado,Nq.a9q] at bj0 ⊢
       clear*-bj0 hJ hJ₄;omega
      ·simp only[Nq.ado,Nq.bdQ] at xj0 ⊢
       clear*-xj0 hJ hJ₄;omega
     ·apply cq7.twoDeep
      ·simp only[Nq.ado,Nq.bmw] at bd0 ⊢
       clear*-bd0 hJ hJ₄;omega
      ·simp only[Nq.ado,Nq.bmx] at bd1 ⊢
       clear*-bd1 hJ hJ₄;omega
      ·simp only[Nq.ado,Nq.bhS] at bd2 ⊢
       clear*-bd2 hJ hJ₄;omega
      ·simp only[Nq.ado,Nq.bhT] at bd3 ⊢
       clear*-bd3 hJ hJ₄;omega
      ·simp only[Nq.ado,Nq.a8X] at xd0 ⊢
       clear*-xd0 hJ hJ₄;omega
      ·simp only[Nq.ado,Nq.bhN] at xd8 ⊢
       clear*-xd8;omega
      ·refine ⟨Nq.ihm d G.middle cov80.1 uncapped,?_⟩
       have pr:=cov80.2
       have hs:=Nq.transfer81 d uncapped
       unfold Nq.deep81 at pr ⊢
       clear*-pr hs
       omega
    have legacy:Nq.tK.paid Nq.ulU 3997610 ((f.WF:ℤ)-5242874)
      (count f.k 0) (count f.k 1) (count f.k 3) den.natDegree (tM f)
      (uhD f).card (uh6 f).card:=by
     simp only[Nq.tK.paid,Nq.ulU] at raw ⊢
     clear*-raw hJ hJ₄;omega
    exact iAr hq f wfLo wfHi height cap ev38 (by clear*-h01;omega)
     plane sh69 middle38 deriv den red S P Az native gap noPay
     (by linarith only[geo.1]) (by linarith only[geo.2]) hsites hmarks GW htau_le
     (by exact_mod_cast uncapped) legacy aot (by clear*-hG;omega)
   have hlegacy:3936928*(count f.k 3:ℤ)+283376*tM f+1003588*den.natDegree+1047959475840<=
     4000000*((f.WF:ℤ)-5242874)+6291243*count f.k 0+3002490*count f.k 1+
        113582*(uhD f).card+449342*(uh6 f).card:=by
    simp only[Nq.tK.paid,fxQ] at common
    clear*-common
    omega
   have pay:bNL.an8 f den.natDegree false:=by
    have cJ:J.card<=2*(uhD f).card:=by simpa only[ite_eq_left sm] using b1
    have cJ₄:J₄.card<=2*(uh6 f).card:=by simpa only[ite_eq_left sm] using b2
    have cm78:J.card<=count f.k 1+tM f:=
     (Finset.card_le_card (show J⊆umK f from Finset.filter_subset _ _)).trans (fJm d)
    by_cases four:F.j=2
    ·obtain⟨bf1,bf2,bf3,bf4,bf5⟩:=extraFour four
     have hB2:7480163*(count f.k 3:ℤ)+728414*tM f+100359*den.natDegree+1048584689280<=4000000*((f.WF:ℤ)-5242874)+5302395*count f.k 0+1968391*count f.k 1+215806*(uhD f).card+853750*(uh6 f).card:=by
      simp only[Nq.ado,Nq.bmy] at bf2
      clear*-bf2 cJ cJ₄
      omega
     have hB3:6071933*(count f.k 3:ℤ)+728414*tM f+1906817*den.natDegree+1048584164992<=4000000*((f.WF:ℤ)-5242874)+7072859*count f.k 0+3725355*count f.k 1+215806*(uhD f).card+853750*(uh6 f).card:=by
      simp only[Nq.ado,Nq.bsE] at bf3
      clear*-bf3 cJ cJ₄
      omega
     exact bNL.iic q hq hsz noPay hsites hmarks (by linarith only[geo.1]) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by clear*-uncapped;omega) GW hlegacy (by clear*-hG;omega) (Int.natCast_nonneg _) (by clear*-wfLo;omega) hB2 hB3
    have small:F.j<=1:=by clear*-sm four;omega
    rcases extraEarly small with ⟨ord,paid,boosted,xo0,xo2,xo4⟩|⟨ord,flat,bz0,bz1⟩|⟨ord,bj0,xj0⟩|⟨ord,bd0,bd1,bd2,bd3,xd0,xd8,cov80⟩
    ·have new1hX1:3936928*(count f.k 3:ℤ)+271000*tM f+979588*den.natDegree+1053202355840<=4000250*((f.WF:ℤ)-5242874)+6291493*count f.k 0+3014740*count f.k 1+56791*(count f.k 1+tM f)+449342*(uh6 f).card:=by
      simp only[Nq.ado,Nq.bys] at boosted
      clear*-boosted cm78 cJ₄
      omega
     exact bNL.il7 q hq hsz noPay hsites hmarks (by linarith only[geo.1]) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by clear*-uncapped;omega) GW hlegacy (by clear*-hG;omega) (Int.natCast_nonneg _) (by clear*-wfLo;omega) new1hX1 (by simp only[Nq.ado,Nq.bGg] at paid;clear*-paid cm78 cJ₄;omega) (by simp only[Nq.ado,Nq.bmY] at xo0;clear*-xo0 cJ cJ₄;omega)
      (by simp only[Nq.ado,Nq.btb] at xo2;clear*-xo2 cJ cJ₄;omega)
      (by simp only[Nq.ado,Nq.bmZ] at xo4;clear*-xo4 cJ cJ₄;omega)
    ·have hB0:393693*(count f.k 3:ℤ)+38338*tM f+763068*den.natDegree+1101014013568<=4000000*((f.WF:ℤ)-5242874)+6350769*count f.k 0+2779489*count f.k 1+11358*(uhD f).card+44934*(uh6 f).card:=by
      simp only[Nq.ado,Nq.bhU] at bz0
      clear*-bz0 cJ cJ₄
      omega
     have hB1:393693*(count f.k 3:ℤ)+38338*tM f+1689698*den.natDegree+1101014800000<=4000000*((f.WF:ℤ)-5242874)+7440737*count f.k 0+5727531*count f.k 1+215806*(uhD f).card+853750*(uh6 f).card:=by
      simp only[Nq.ado,Nq.bde] at bz1
      clear*-bz1 cJ cJ₄
      omega
     exact bNL.iid q hq hsz noPay hsites hmarks (by linarith only[geo.1]) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by clear*-uncapped;omega) GW hlegacy (by clear*-hG;omega) (Int.natCast_nonneg _) (by clear*-wfLo;omega) hB0 hB1
      (by simp only[Nq.ado,Nq.bNS] at flat;clear*-flat cJ cJ₄;omega)
    ·have hB0:393693*(count f.k 3:ℤ)+728414*tM f+1782685*den.natDegree+1101015586432<=4000000*((f.WF:ℤ)-5242874)+7271588*count f.k 0+4827139*count f.k 1+11358*(uhD f).card+44934*(uh6 f).card:=by
      simp only[Nq.ado,Nq.a9q] at bj0
      clear*-bj0 cJ cJ₄
      omega
     have hJ1Pair79:7480163*(count f.k 3:ℤ)+38338*tM f+100359*den.natDegree+1101014275712<=4000000*((f.WF:ℤ)-5242874)+5530656*count f.k 0+1514610*count f.k 1+215806*(uhD f).card+853750*(uh6 f).card:=by
      simp only[Nq.ado,Nq.bdQ] at xj0
      clear*-xj0 cJ cJ₄
      omega
     exact bNL.ip8 q hq hsz noPay hsites hmarks (by linarith only[geo.1]) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by clear*-uncapped;omega) GW hlegacy (by clear*-hG;omega) (Int.natCast_nonneg _) (by clear*-wfLo;omega) hB0 hJ1Pair79
    ·have hB0:7092643*(count f.k 3:ℤ)+728414*tM f+1038170*den.natDegree+1048580232832<=4000000*((f.WF:ℤ)-5242874)+6220307*count f.k 0+3110141*count f.k 1+215806*(uhD f).card+853750*(uh6 f).card:=by
      simp only[Nq.ado,Nq.bmw] at bd0
      clear*-bd0 cJ cJ₄
      omega
     have hB3:393693*(count f.k 3:ℤ)+728414*tM f+314632*den.natDegree+1048580494976<=4000000*((f.WF:ℤ)-5242874)+5093669*count f.k 0+2177929*count f.k 1+11358*(uhD f).card+853750*(uh6 f).card:=by
      simp only[Nq.ado,Nq.bhT] at bd3
      clear*-bd3 cJ cJ₄
      omega
     exact bNL.iib q hq hsz noPay hsites hmarks (by linarith only[geo.1]) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by clear*-uncapped;omega) GW hlegacy (by clear*-hG;omega) (Int.natCast_nonneg _) (by clear*-wfLo;omega) hB0 hB3
      (by simp only[Nq.ado,Nq.bmx] at bd1;clear*-bd1 cJ cJ₄;omega)
      (by simp only[Nq.ado,Nq.bhS] at bd2;clear*-bd2 cJ cJ₄;omega)
      (by simp only[Nq.ado,Nq.bhN] at xd8;clear*-xd8 cJ cJ₄;omega)
      (by simp only[Nq.ado,Nq.a8X] at xd0;clear*-xd0 cJ cJ₄;omega)
   exact bNL.uzB hq f wfLo wfHi height den red cap ev38 (by clear*-h01;omega)
    S P Az native gap (bNL.uzX hq f wfLo height cap den red pay)
  ·have common:Nq.tK.paid ehb 4344041 ((f.WF:ℤ)-5242874)
    (count f.k 0) (count f.k 1) (count f.k 3) den.natDegree (tM f)
    (uhD55 f).card (uh655 f).card:=by
    have sub:J.card<=(umK f).card:=Finset.card_le_card (Finset.filter_subset _ _)
    have sel:=u2x55 (f:=f)
    simp only[ite_eq_left sm] at b1 b2
    have selOld:=u2x (f:=f)
    have lx:(uh6 f).card<=(uhD f).card:=Finset.card_le_card Finset.inter_subset_left
    have ly:(uh6 f).card<=(utI f).card:=Finset.card_le_card Finset.inter_subset_right
    have sz55:=uDit55 (f:=f)
    have aux:=raw (uhD55 f).card (by clear*-b1 selOld sel sub;omega) (by clear*-b1 selOld sel sub;omega)
    simp only[Nq.tK.paid,ehb,Nq.un9] at aux ⊢
    clear*-b2 aux lx ly sz55 selOld;omega
   have dLW:ecf.an8 f den.natDegree false:=
    ecf.uxc q hq (by clear*-wfLo wfHi;omega) (by clear*-wfLo wfHi;omega)
     (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
     (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by clear*-wfLo plane;omega)
     (by rw[<- hthree_eq];exact_mod_cast hEn3) htau_le (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.ofNat_le.mpr (Finset.card_le_card Finset.inter_subset_left)) (by clear*-wfLo middle38 hthree_eq ev38;omega) (by clear*-wfLo middle38 hthree_eq ev38;omega)
     (by clear*-wfLo sh69;omega) (by rw[u2x55];exact_mod_cast min_le_left (55000:ℕ) (umK f).card) common
   exact ecf.uzB hq f wfLo wfHi height den red cap ev38 (by clear*-h01;omega) S P Az native gap
    (ecf.uzX hq f wfLo height cap den red dLW)
 ·have size72:(count f.k 3:ℤ)<=99880:=by
   clear*-ev38 hthree_eq
   omega
  rcases mll (Int.natCast_nonneg _) (Int.natCast_nonneg _) size72 (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by clear*-wfHi;omega) geo.1 raw with ⟨short72,raw⟩|raw
  ·have common:Nq.tK.paid Nq.arx 4111615 ((f.WF:ℤ)-5242874)
    (count f.k 0) (count f.k 1) (count f.k 3) den.natDegree (tM f)
    (uhD f).card (uh6 f).card:=by
    clear*-raw b1 b2 sm
    simp only[Nq.tK.paid,Nq.arx,ite_eq_right sm] at raw b1 b2 ⊢
    omega
   have dLW:dhn.an8 f den.natDegree false:=
    dhn.uxc q hq (by clear*-wfLo wfHi;omega) (by clear*-wfLo wfHi;omega)
     (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
     (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by clear*-wfLo plane;omega)
     (by rw[<- hthree_eq];exact_mod_cast hEn3) htau_le (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.ofNat_le.mpr (Finset.card_le_card Finset.inter_subset_left)) (by clear*-wfLo middle38 hthree_eq ev38;omega) (by clear*-wfLo middle38 hthree_eq ev38;omega)
     (by clear*-wfLo sh69;omega) (by rw[u2x];exact_mod_cast min_le_left (45000:ℕ) (umK f).card) short72 common
   exact dhn.uzB hq f wfLo wfHi height den red cap ev38 (by clear*-h01;omega) S P Az native gap
    (dhn.uzX hq f wfLo height cap den red dLW)
  ·have common:Nq.tK.paid Nq.uka 4131756 ((f.WF:ℤ)-5242874)
    (count f.k 0) (count f.k 1) (count f.k 3) den.natDegree (tM f)
    (uhD f).card (uh6 f).card:=by
    clear*-raw b1 b2 sm
    simp only[Nq.tK.paid,Nq.uka,ite_eq_right sm] at raw b1 b2 ⊢
    omega
   have dLW:eds.an8 f den.natDegree false:=
    eds.uxc q hq (by clear*-wfLo wfHi;omega) (by clear*-wfLo wfHi;omega)
     (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
     (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by clear*-wfLo plane;omega)
     (by rw[<- hthree_eq];exact_mod_cast hEn3) htau_le (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.ofNat_le.mpr (Finset.card_le_card Finset.inter_subset_left)) (by clear*-wfLo middle38 hthree_eq ev38;omega) (by clear*-wfLo middle38 hthree_eq ev38;omega)
     (by clear*-wfLo sh69;omega) (by rw[u2x];exact_mod_cast min_le_left (45000:ℕ) (umK f).card) (by simp only[Nq.tK.paid,Nq.uka] at common;clear*-common;omega)
   exact eds.uzB hq f wfLo wfHi height den red cap ev38 (by clear*-h01;omega) S P Az native gap
    (eds.uzX hq f wfLo height cap den red dLW)
end ProximityPrize.SubmissionBinaryLower.ufn
end
end UnitBetaClose62
end ProofsBetaClose62
