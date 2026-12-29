import ProximityPrize.SubmissionBinaryLower.OuterStable72
import ProximityPrize.SubmissionBinaryLower.OuterSpots72
import ProximityPrize.SubmissionBinaryLower.CrossEF71
import ProximityPrize.SubmissionBinaryLower.GateShort41
set_option Elab.async false
set_option linter.all false
noncomputable section
section ProofsOuterNative72
set_option maxHeartbeats 800000
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.uiU
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary ubY
open ubi ubw ucZ ucK ucb
open scoped Classical BigOperators
section
open uck udR
variable {K:Type} [Field K] [CharP K 2] {I:Type} [Fintype I]
local notation "A" =>Polynomial K
local notation "B" =>Polynomial (Polynomial K)
local notation "P" =>ContactPoly (Polynomial K)
local notation (priority:=high) "X" =>Polynomial.X
private theorem degree6477 {f:P} (fw:wdeg 1048575 f<=5669630)
 (i:ℕ) (hi:i<=4) (quartic:(f.coeff 1).natDegree=4):
 (cf f 1 i).natDegree+i*1048575+1048574<=5669630:=by
 by_cases ne:cf f 1 i=0
 ·rw[ne,natDegree_zero];omega
 exact (ug4 _ _ _).mp fw 1 i (cf f 1 i).natDegree (by change (cf f 1 i).coeff _≠0;rw[coeff_natDegree];exact leadingCoeff_ne_zero.mpr ne)
private theorem stable6477 {f:P} {q:ℕ} (x:I->K) (sz:Fintype.card I=2097152)
 (fn:f≠0) (sl:f.natDegree=1) (iv:contactDeriv f=0) (qu:(f.coeff 1).natDegree=4)
 (fw:wdeg 1048575 f<=5669630) (ht:mixed q f<=42*q):
 ∃ (h:B) (E:Finset K),Gate f h (mixed q f)/\h.natDegree<=426756/\
  E.card<=470000000*q/\∀z∉E,Clear x f h z/\Caught x f h z:=by
 by_cases tn:head f=0
 ·refine ⟨1,∅,⟨one_ne_zero,?_,fun _=>one_dvd _,Or.inl rfl⟩,by simp,by simp,?_⟩
  ·intro i;simp [coeff_one];split<;>simp
  intro z hz
  refine ⟨⟨by simp[whL],by simp[whL],by simp[whL,isCoprime_one_left],fun i=>by simp[whL,isCoprime_one_left]⟩,?_⟩
  intro l _ hl;simp [tn,whL] at hl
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
  rw[<-qu,coeff_natDegree]
  apply leadingCoeff_ne_zero.mpr
  rw[<-sl,coeff_natDegree];exact leadingCoeff_ne_zero.mpr fn
 have ad:a.natDegree<=426756:=by have u:=degree6477 fw 4 (by decide) qu;unfold a;omega
 have bd:b.natDegree<=2523906:=by have u:=degree6477 fw 2 (by decide) qu;unfold b;omega
 have cd:c.natDegree<=4621056:=by have u:=degree6477 fw 0 (by decide) qu;unfold c;omega
 have sh:=shape sl iv
 have hd:(head f).natDegree<=426756:=by
  rw[<-sh.1];exact (natDegree_derivative_le a).trans ((Nat.sub_le ..).trans ad)
 have xn:nodes x≠0:=Finset.prod_ne_zero_iff.mpr fun i _=>X_sub_C_ne_zero _
 have xd:(nodes x).natDegree=2097152:=by
  unfold nodes;rw[natDegree_prod _ _ (fun i _=>X_sub_C_ne_zero (x i))];simp[sz]
 have mn:(nodes x).map C≠(0:B):=(Polynomial.map_ne_zero_iff C_injective).mpr xn
 have dn:d≠0:=mul_ne_zero tn mn
 have dd:d.natDegree<=2523908:=by
  refine natDegree_mul_le.trans ?_
  have l:((nodes x).map C:B).natDegree<=(nodes x).natDegree:=natDegree_map_le
  omega
 have pd:peak d (mixed q f):=(pc 0 5).prod (xji x) tn mn
 obtain ⟨j,E,jn,ja,jb,ec,je⟩:=pair (b:=b) an (pc 1 4) (pc 1 2)
 have pj:peak j (mixed q f):=(pc 1 4).dvd an ja
 obtain ⟨g,F,gn,gj,gc,fc,ge⟩:=pair (b:=c) jn pj (pc 1 0)
 obtain ⟨h,hn,hg,cp,he⟩:=leave (d:=d) gn
 have ha:=hg.trans (gj.trans ja)
 have ph:peak h (mixed q f):=(pc 1 4).dvd an ha
 have de:=(natDegree_le_of_dvd ha an).trans ad
 obtain ⟨G,uc,u⟩:=qCG hn dn ph pd cp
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
 have eq:whL d z=whL (head f) z*nodes x:=by
  unfold d whL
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
local notation "K" =>BinaryIRSProfile.Field
local notation "L" =>AlgebraicClosure K
local notation "jK" =>algebraMap K L
local notation "I" =>BinaryIRSProfile.Index
local notation (priority:=high) "X" =>Polynomial.X
variable {u₀ u₁:I-> K} {q:ℕ} {f:Model u₀ u₁ q} {z:K} {p:K[X]} {a:Finset I}
theorem bottom (d:NativeAt f z p a):d.D.gj 0=whL (cf f.F 1 0) z:=by
 have even:d.D.f1.coeff 0=d.D.gj 0:=by simpa using d.D.ukh 0
 have eq:d.D.f1=(ubu f.F z).coeff 1:=by
  rw[<-d.contact]
  unfold ubY.ubN.f1
  rfl
 rw[<-even,eq]
 simp only[whL,cf,ubu,Polynomial.coeff_map,Polynomial.coe_mapRingHom]
theorem qaC (d:NativeAt f z p a) {h:K[X][X]}
 (ok:Clear BinaryIRSProfile.domain f.F h z)
 (ct:Caught BinaryIRSProfile.domain f.F h z):
 (spots d.D).card<=h.natDegree:=by
 let r:=(whL h z).map jK
 have inj:Function.Injective jK:=(algebraMap K L).injective
 have rn:r≠0:=(Polynomial.map_ne_zero_iff inj).mpr ok.hn
 have rd:r.natDegree=h.natDegree:=(natDegree_map_eq_of_injective inj _).trans ok.degree
 have sub:spots d.D⊆r.roots.toFinset:=by
  intro x hx
  obtain ⟨e,hx,hl,hb,hc⟩:=Finset.mem_filter.mp hx
  have ha:((d.D.gj 2).map jK).eval x=0:=((mem_roots
   (by intro z;rw[z,map_zero,eval_zero] at hl;exact hl rfl)).mp (Multiset.mem_toFinset.mp e))
  refine Multiset.mem_toFinset.mpr ((mem_roots rn).mpr ?_)
  let l:K[X]→+*L:=(evalRingHom x).comp (mapRingHom jK)
  have off:l (nodes BinaryIRSProfile.domain)≠0:=by
   unfold nodes;rw[map_prod]
   apply Finset.prod_ne_zero_iff.mpr
   intro i _
   change ((X-C (BinaryIRSProfile.domain i)).map jK).eval x≠0
   rw[Polynomial.map_sub,map_X,map_C,eval_sub,eval_X,eval_C]
   exact sub_ne_zero.mpr fun he=>hx ⟨i,he⟩
  have h2:d.D.gj 2=whL (cf f.F 1 4) z:=d.wka
  have h1:d.D.gj 1=whL (cf f.F 1 2) z:=d.wje
  rw[h2] at ha hl
  rw[h1] at hb
  rw[bottom d] at hc
  apply ct l off _ ha hb hc
  rw[<-(shape f.slope f.invariant).1]
  unfold whL at hl ⊢
  rw[derivative_map,derivative_map] at hl
  exact hl
 exact (Finset.card_le_card sub).trans ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans rd.le))
def Ready (f:Model u₀ u₁ q) (S:Finset K):Prop:=
 ∃ h:K[X][X],Gate f.F h (mixed q f.F)/\h.natDegree<=426756/\
  ∀z∈S,Clear BinaryIRSProfile.domain f.F h z/\Caught BinaryIRSProfile.domain f.F h z
theorem ready (f:Model u₀ u₁ q) (fw:f.WF<=5669630) (ht:mixed q f.F<=42*q):
 ∃ E:Finset K,E.card<=470000000*q/\∀ S:Finset K,(∀z∈S,z∉E)->Ready f S:=by
 obtain ⟨h,E,g,d,ec,t⟩:=stable6477 BinaryIRSProfile.domain BinaryIRSProfile.card_index f.irreducible.ne_zero f.slope f.invariant f.quartic
  (f.fw.le.trans fw) ht
 exact ⟨E,ec,fun S hz=>⟨h,g,d,fun z e=>t z (hz z e)⟩⟩
end ProximityPrize.SubmissionBinaryLower.uiU
end ProofsOuterNative72
section ProofsGateWr72
set_option autoImplicit false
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
private theorem VxS {R:Type} [Fintype R] (m s b J T:ℕ)
 (lo:2*m<=J+s) (hi:b<=m) (n:ℕ) (g:R->ℕ)
 (cnt:Fintype.card R=n) (eq: ∀j,g j=m):
 (∑j,Fintype.card (ubo.Tests (g j) s b J T))=
 n*(feeRows m s b J*(T+1)):=by
 simp only[eq,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,cnt,
  ubo.card_tests m s b J T lo hi]
 rfl
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
attribute [local irreducible] rankKerD localMoment
namespace Wr72
private theorem uox0:affineMoments 1048575 4023 22892 4024=![8098300,21719640600,0,0x50e96f0b9ce0dc,0x3b9b7826761a4712a,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uox:affineMoments 1048575 4023 22892 22892=![84013698,1043351113902,0,0xf2ec8100a47dc4c,0x3914355ebc72c9bf18c,0,0,0]:=by
 apply udB 1048575 4023 22892 4024 9434 0 4023 0 4024 0 0 (by decide) _ _ uox0
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uoy:moments 1048575 4023 22892=
 (84013698,1043351113902,0xf2ec8100a47dc4c,0x3914355ebc72c9bf18c):=by
 rw[uj1,uox];rfl
private theorem uou0:affineMoments 1048575 4022 22887 4023=![8094276,21703452048,0,0x50d9fec48f67a8,0x3b8c4e4facce8c0fe,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uou:affineMoments 1048575 4022 22887 22887=![83974716,1042636836744,0,0xf2c1ee0296a2150,0x39070216ac53637fdc6,0,0,0]:=by
 apply udB 1048575 4022 22887 4023 9432 0 4022 0 4023 0 0 (by decide) _ _ uou0
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uov:moments 1048575 4022 22887=
 (83974716,1042636836744,0xf2c1ee0296a2150,0x39070216ac53637fdc6):=by
 rw[uj1,uou];rfl
private theorem loc0:rankKerD 7662 4023=185068784103/\localMoment 7662 4023=1217503652901572:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc1:rankKerD 7662 4022=185032804170/\localMoment 7662 4022=1217192906952331:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc2:rankKerD 7661 4022=184979253633/\localMoment 7661 4022=1216720668769888:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc3:rankKerD 7660 4022=184925711141/\localMoment 7660 4022=1216248553852935:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc4:rankKerD 8100 4023=209302515774/\localMoment 8100 4023=1436476148494326:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc5:rankKerD 8098 4022=209147253272/\localMoment 8098 4022=1435055557839059:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc6:rankKerD 9435 4023=292689045474/\localMoment 9435 4023=2263867119515246:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc7:rankKerD 9432 4022=292426464735/\localMoment 9432 4022=2261148486814191:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,1264,14776532992,180,110,428055,12995914211,(if q=1 then 27770350051 else 49043870840),0,0⟩
theorem priced (q:ℕ) (hq:q=1\/q=2):
 uhe.allowance 7662 38983 41559058379 331092899 q (456645104*q)
  (5936200000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl|rfl<;>decide +kernel
noncomputable def ufJ {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):ℕ:=
 15324*A6430+876*(regular f).card+0*235920+3546*(three f).card -
  0*(f.WF-5242874)-1
noncomputable def ucC {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 if f.k i=0 then 7662
 else if f.k i=1 then 7662
 else if f.k i=2 then (if i∈regular f then 8100 else 7662)
 else 9435
noncomputable def ufg {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 if i∈regular f then 438 else 0
def uc6 (q T H m k:ℕ):ℤ:=
 (rankKerD m 4023:ℤ)*(T+1)-q*localMoment m 4023 -
  ((rankKerD (m-k) 4022:ℤ)*((T:ℤ)-H+1)-q*localMoment (m-k) 4022)
def uhE (q T H:ℕ) (n₀ n₁ n₃ nᵣ nₑ:ℕ):ℤ:=
 (n₀:ℤ)*uc6 q T H 7662 0 +
 (n₁:ℤ)*uc6 q T H 7662 1 +
 (nₑ:ℤ)*uc6 q T H 7662 2 +
 (nᵣ:ℤ)*uc6 q T H 8100 2 +
 (n₃:ℤ)*uc6 q T H 9435 3
def ueB (q:ℕ) (W WF:ℤ) (H n₀ n₁ n₃ nᵣ nₑ:ℕ):ℤ:=
 let T:=456476138*q
 ((W+1)*(((T:ℤ)+1)*84013698-q*1043351113902) -
  (((T:ℤ)+1)*1094031730715122764-q*16846729382711061639564)) -
 ((W-WF+2)*(((T:ℤ)-H+1)*83974716-q*1042636836744) -
  (((T:ℤ)-H+1)*1093282757660516688-q*16831510451824841194950)) -
 2*(uhE q T H n₀ n₁ n₃ nᵣ nₑ +
  (nᵣ:ℤ)*(feeRows 8100 4023 438 22891:ℤ)*((T:ℤ)+4023*H+1))
def ug6 (q:ℕ) (upper:Bool) (t n₀ n₁ n₃ nₑ:ℤ):ℤ:=
 if q=1 then
  if upper=false then
   -12166911569264095645730+38331411496464780*t+97769230800848418*n₀+48881090534940018*n₁-46005433078920382*n₃+294723577148*nₑ
  else
   -12166860724518188425178+38331407969526708*t+97769817471358746*n₀+48881681703695454*n₁-46001360953494202*n₃+890389901912*nₑ
 else
  if upper=false then
   -24333823111878065568324+76662822908954844*t+195538461387510778*n₀+97762180962795052*n₁-92010866057055382*n₃+589447154296*nₑ
  else
   -24333721422386251127220+76662815855078700*t+195539634728531434*n₀+97763363300305924*n₁-92002721806203022*n₃+1780779803824*nₑ
theorem unk (q:ℕ) (hq:q=1\/q=2) (upper:Bool)
 (t:ℤ) (n₀ n₁ n₃ nᵣ nₑ:ℕ) (partition:n₀+n₁+n₃+nᵣ+nₑ=2097152):
 ueB q (15324*A6430-1+876*(nᵣ:ℤ)+0*(235920-t)+3546*(n₃:ℤ))
  (t+5242874) ((if upper then 42 else 0)*q) n₀ n₁ n₃ nᵣ nₑ=
 ug6 q upper t n₀ n₁ n₃ nₑ:=by
 have part:(nᵣ:ℤ)=2097152-(n₀:ℤ)-n₁-n₃-nₑ:=by omega
 rcases hq with rfl | rfl<;>cases upper <;>
  norm_num[ueB,ug6,uhE,uc6,feeRows,A6430,
   loc0.1,loc0.2,loc1.1,loc1.2,loc2.1,loc2.2,loc3.1,loc3.2,loc4.1,loc4.2,loc5.1,loc5.2,loc6.1,loc6.2,loc7.1,loc7.2,part] <;>ring
private theorem usC (q:ℕ) (W WF:ℤ) (H n₀ n₁ n₃ nᵣ nₑ:ℕ)
 (hp:0<q) (hi:H<=42*q)
 (p0:0<ueB q W WF 0 n₀ n₁ n₃ nᵣ nₑ)
 (p1:0<ueB q W WF (42*q) n₀ n₁ n₃ nᵣ nₑ):
 0<ueB q W WF H n₀ n₁ n₃ nᵣ nₑ:=by
 have eq:(42*(q:ℤ))*ueB q W WF H n₀ n₁ n₃ nᵣ nₑ=
  ((42*(q:ℤ))-H)*ueB q W WF 0 n₀ n₁ n₃ nᵣ nₑ +
  (H:ℤ)*ueB q W WF (42*q) n₀ n₁ n₃ nᵣ nₑ:=by
  unfold ueB uhE uc6
  push_cast;ring
 by_contra! hle
 have hL:42*(q:ℤ)*ueB q W WF H n₀ n₁ n₃ nᵣ nₑ<=0:=
  mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
 have h1:0<=(H:ℤ):=Int.natCast_nonneg H
 have h2:0<=42*(q:ℤ)-H:=by omega
 rcases (show 0<(H:ℤ)\/0<42*(q:ℤ)-H by omega) with a | a
 ·have:=mul_pos a p1;have:=mul_nonneg h2 p0.le;omega
 ·have:=mul_pos a p0;have:=mul_nonneg h1 p1.le;omega
def ulO (q:ℕ) (t n₀ n₁ n₃ nₑ:ℤ):Prop:=
 0<ug6 q false t n₀ n₁ n₃ nₑ/\
 0<ug6 q true t n₀ n₁ n₃ nₑ
theorem usD (q:ℕ) (hq:q=1\/q=2)
 (t n₀ n₁ n₃ nₑ:ℕ) (h3:n₃<=t) (hv:n₃<=95320) (ht:t<=426756)
 (hfail:¬ulO q t n₀ n₁ n₃ nₑ):
 1000*t+1275*(2*n₀+n₁)<=317447000+1200*n₃:=by
 unfold ulO at hfail
 by_cases h0:0<ug6 q false t n₀ n₁ n₃ nₑ
 ·have h1:ug6 q true t n₀ n₁ n₃ nₑ<=0:=le_of_not_gt (fun h=>hfail ⟨h0,h⟩)
  rcases hq with rfl|rfl<;>unfold ug6 at h1<;>omega
 ·have h1:ug6 q false t n₀ n₁ n₃ nₑ<=0:=le_of_not_gt h0
  rcases hq with rfl|rfl<;>unfold ug6 at h1<;>omega
def uj2 (u₀ u₁:I->K) (q:ℕ) (S:Finset K) (P:K->K[X]) (Az:K->Finset I):Prop:=
 ∃ (Q:BiPoly (Polynomial K)) (E:Finset K),Q≠0/\Q.natDegree<=38983/\
  E.card<=2097152*(42*q)/\
  (∀ j a,((Q.coeff j).coeff a).natDegree<=456645104*q)/\
  ubm Q wY<=41559058379/\
  (∀ z∈S,z ∉ E->BCHKSSubstitutionVanish.triEval Q z (P z)=0)/\
  (∀ z∈S,(ubm Q wY:ℤ) -
   (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(7662:ℤ)*((Az z).card-(A6430:ℤ))<=331092899)
private theorem un8 (W q T:ℕ) (h:1048575*22891<=W) (r:q*22891<=T+1):
 (linearDimension 1048575 W 4023 q T 22891 1:ℤ)=
  ((W:ℤ)+1)*(((T:ℤ)+1)*84013698-q*1043351113902) -
   (((T:ℤ)+1)*1094031730715122764-q*16846729382711061639564):=by
 have ss:=ulF 1048575 W 4023 q T 22891 1 (by decide) (by decide) h r
 dsimp only at ss;rw[uoy] at ss;dsimp only at ss;zify at ss;linear_combination ss
private theorem un5 (W WF q T H:ℕ) (hW:WF<=W) (hT:H<=T)
 (h:1048575*22886<=W-WF) (r:q*22886<=T-H+1):
 (linearDimension 1048575 (W-WF) 4022 q (T-H) 22886 2:ℤ)=
  ((W:ℤ)-WF+2)*(((T:ℤ)-H+1)*83974716-q*1042636836744) -
   (((T:ℤ)-H+1)*1093282757660516688-q*16831510451824841194950):=by
 have cs:=ulF 1048575 (W-WF) 4022 q (T-H) 22886 2 (by decide) (by decide) h r
 dsimp only at cs;rw[uov] at cs;dsimp only at cs;zify [hW,hT] at cs;linear_combination cs
private theorem usG
 {K':Type} [Field K'] [CharP K' 2]
 {I' R':Type*} [Fintype I'] [DecidableEq I'] [Fintype R']
 {w W WF s q T H J:ℕ} (hw:1<w) (hs:1<=s) (hH:H<=T)
 (x:I' ↪ K') (y:I'->K'[X]) (hy: ∀ i,(y i).natDegree<=q)
 (k m b:I'->ℕ) (reg:R'->I') (br:R'->ℕ)
 (R₀:Finset I') (extra:ℕ)
 (cover: ∀ i∈R₀,∃ r,reg r=i/\br r=extra)
 (marks: ∀ i,b i≠0->∃ r,reg r=i/\br r=b i)
 (fc:KerDIdx w WF 1->K'[X]) (F:ContactPoly (Polynomial K'))
 (heq:F=∑ e,cC (fc e)*ucS e.1) (height:mixed q F<=H)
 (hirr:Irreducible F) (slope:F.natDegree=1) (inv:contactDeriv F=0)
 (fweight:wdeg w F<=WF) (hwf:w-1<=WF)
 (hirrK:Irreducible (liftCRat F)) (total:totalDegree F=5)
 (quartic:(F.coeff 1).natDegree=4) (fdeg: ∀ j,(F.coeff j).natDegree<=5)
 (ord: ∀ i,twOrdGE (localized (x i) (y i) fc) (k i))
 (exactOrd: ∀ i,∃ a b,a+b=k i/\twCoeff (localized (x i) (y i) fc) a b≠0)
 (kreg: ∀ r,k (reg r)=2) (regF: ∀ r,evalXAt (F.coeff 1) (x (reg r))≠0)
 (surplus:(∑ i,Fintype.card (Seeds (m i) s q T)) +
  (∑ r,Fintype.card (ubo.Tests (m (reg r)) s (br r) J (T+s*H))) +
  Fintype.card (TotalSlots w (W-wdeg w F) (s-1) q (T-mixed q F) (J-5)) <
  Fintype.card (TotalSlots w W s q T J) +
   (∑ i,Fintype.card (Seeds (m i-k i) (s-1) q (T-H)))):
 ∃ (Q:BiPoly (Polynomial K')) (E:Finset K'),Q≠0/\Q.natDegree<=J+4*s/\
  E.card<=Fintype.card R'*H/\(∀ j a,((Q.coeff j).coeff a).natDegree<=T+s*H)/\
  ubm Q w+2*extra*R₀.card<=W+s*(WF-(w-1))/\
  (∀ i,resultantOrder (m i) (k i) s<=lineOrd Q (x i) (y i)+(if i∈R₀ then 2*extra else 0))/\
  ∀ z ∉ E,∀ (P:K'[X]) (Az:Finset I'),P.natDegree<=w->evalContact (ubu F z) P=0->
   (∀ i,i∈Az↔P.eval (x i)=(y i).eval z)->
   W<(∑ i,if i∈Az then 2*m i else 2*b i)->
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
  rw[exRows,exCols,add_zero,add_zero];exact surplus
 obtain ⟨u,v,n,td,pr,re,_⟩:=interpolate hw hs hH (le_refl JB) x y hy k m reg
  (Empty.elim:Empty->I') br Empty.elim fc F heq height hirr slope inv hirrK total fdeg ord exactOrd
  Empty.elim Empty.elim Empty.elim (fun x=>x.elim) (fun x=>x.elim)
  (fun x=>x.elim) (fun x=>x.elim) hae
 have deg:=udj.uq4 F (source q T u) s J (fdeg 0) quartic.le td
 exact urR hw hs x y reg (Empty.elim:Empty->I')
  R₀ extra k m b br Empty.elim Empty.elim cover (fun i hi=>Or.inl (marks i hi))
  fc F heq height hirr slope inv fweight hwf quartic ord kreg regF
  u v n deg pr re Empty.elim (fun x=>x.elim) (fun x=>x.elim)
private theorem un7 {u₀ u₁:I->K} {q:ℕ}
 (f:Model u₀ u₁ q) (T H:ℕ) (kcap: ∀ i,f.k i<=3):
 (∑ i:I,uc6 q T H (ucC f i) (f.k i))=
  uhE q T H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card
   (Finset.univ.filter fun i:I=>f.k i=2/\i ∉ regular f).card:=by
 let s0:=Finset.univ.filter fun i:I=>f.k i=0
 let s1:=Finset.univ.filter fun i:I=>f.k i=1
 let s2e:=Finset.univ.filter fun i:I=>f.k i=2/\i ∉ regular f
 let s2r:=regular f
 let s3:=Finset.univ.filter fun i:I=>f.k i=3
 have hpart: ∀ i:I,
  uc6 q T H (ucC f i) (f.k i)=
   (if i∈s0 then uc6 q T H 7662 0 else 0) +
   (if i∈s1 then uc6 q T H 7662 1 else 0) +
   (if i∈s2e then uc6 q T H 7662 2 else 0) +
   (if i∈s2r then uc6 q T H 8100 2 else 0) +
   (if i∈s3 then uc6 q T H 9435 3 else 0):=by
  intro i;have hk:=kcap i
  have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=>h (Finset.mem_filter.mp hr).2.1
  interval_cases hki:f.k i
  ·have nr:=notreg (by decide);simp[s0,s1,s2e,s2r,s3,hki,nr,ucC]
  ·have nr:=notreg (by decide);simp[s0,s1,s2e,s2r,s3,hki,nr,ucC]
  ·by_cases hr:i∈regular f<;>simp[s0,s1,s2e,s2r,s3,hki,hr,ucC]
  ·have nr:=notreg (by decide);simp[s0,s1,s2e,s2r,s3,hki,nr,ucC]
 simp only[hpart,Finset.sum_add_distrib,<- Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
 rfl
private theorem urQ {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q)
 (kcap: ∀ i,f.k i<=3) (Az:Finset I):
 (f.WF:ℤ)-1048574 - ∑ i∈Az,(2*(f.k i:ℤ)-1)=G_val f.WF f.k Az:=by
 have hsum:(∑ i∈Az,(2*(f.k i:ℤ)-1))=
  (((Az.filter fun i=>f.k i=1).card+3*(Az.filter fun i=>f.k i=2).card +
   5*(Az.filter fun i=>3<=f.k i).card:ℕ):ℤ) -
  ((Az.filter fun i=>f.k i=0).card:ℤ):=by
  have term (i:I):(2*(f.k i:ℤ)-1)=(if f.k i=1 then (1:ℤ) else 0) +
   (if f.k i=2 then 3 else 0)+(if 3<=f.k i then 5 else 0) -
   (if f.k i=0 then 1 else 0):=by
   have hk:=kcap i;interval_cases f.k i<;>norm_num
  simp only[term,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_ite,
   Finset.sum_const_zero,add_zero,sub_zero,Finset.sum_const,nsmul_eq_mul]
  push_cast;ring
 unfold G_val;rw[hsum,show ((wY-1:ℕ):ℤ)=1048574 by decide];ring
private theorem un6 {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q)
 (kcap: ∀ i,f.k i<=3) (wfLo:5242874<=f.WF) (wfHi:f.WF<=5669630)
 (Az:Finset I) (many:A6430<=Az.card) (forced:three f ⊆ Az)
 (gapLo:0<=G_val f.WF f.k Az):
 ufJ f < ∑ i:I,if i∈Az then 2*ucC f i else 2*ufg f i:=by
 have hsite (i:I):
  (if i∈Az then 2*ucC f i else 2*ufg f i)=
   (if i∈Az then 15324 else 0)+(if i∈regular f then 876 else 0) +
   (if i∈three f then 3546 else 0):=by
  have hk:=kcap i
  have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=>h (Finset.mem_filter.mp hr).2.1
  by_cases hA:i∈Az
  ·interval_cases hki:f.k i
   ·have nr:=notreg (by decide);simp[hA,hki,nr,three,ucC]
   ·have nr:=notreg (by decide);simp[hA,hki,nr,three,ucC]
   ·by_cases hr:i∈regular f<;>simp[hA,hki,hr,three,ucC]
   ·have nr:=notreg (by decide);simp[hA,hki,nr,three,ucC]
  ·have nt:i ∉ three f:=fun ht=>hA (forced ht)
   by_cases hr:i∈regular f<;>simp[hA,hr,nt,ufg]
 have hsum:((∑ i:I,if i∈Az then 2*ucC f i else 2*ufg f i:ℕ):ℤ)=
  15324*(Az.card:ℤ)+876*((regular f).card:ℤ)+3546*((three f).card:ℤ):=by
  simp only[hsite,Finset.sum_add_distrib,Finset.sum_ite_mem,Finset.univ_inter,
   Finset.sum_const,smul_eq_mul];push_cast;ring
 have hW:(ufJ f:ℤ)=
  15324*A6430-1+876*((regular f).card:ℤ)+3546*((three f).card:ℤ):=by
  unfold ufJ A6430;omega
 apply Int.ofNat_lt.mp;rw[hsum,hW]
 have hA:(1476740:ℤ)<=(Az.card:ℤ):=by exact_mod_cast many
 have hA6430:(A6430:ℤ)=1476740:=rfl
 rw[hA6430];omega
private theorem usE (wf nr n₃:ℕ) (hwfLo:5242874<=wf) (hwfHi:wf<=5669630)
 (hnr:2097152-50000-285962<=nr):
 let W:=15324*1476740+876*nr+0*235920+3546*n₃-0*(wf-5242874)-1
 1048575*22891<=W/\1048575*22886<=W-wf/\wf<=W:=by
 dsimp only;omega
private theorem usF (wf nr n₃ Wq:ℕ) (hwfLo:5242874<=wf) (hwfHi:wf<=5669630)
 (hn₃:n₃<=95320)
 (hwt:Wq+876*nr<=
  (15324*1476740+876*nr+0*235920+3546*n₃-0*(wf-5242874)-1) +
   4023*(wf-1048574)):
 Wq<=41559058379:=by
 omega
theorem usB {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
 (f:Model u₀ u₁ q) (wfLo:5242874<=f.WF) (wfHi:f.WF<=5669630)
 (height:mixed q f.F<=42*q) (kcap: ∀ i,f.k i<=3)
 (h3:count f.k 3<=f.WF-5242874)
 (pCap:count f.k 0+count f.k 1<=244600+2*count f.k 3)
 (evCap:(Finset.univ.filter fun i:I=>f.k i=2/\i ∉ regular f).card +
  3*(three f).card<=285962)
 (vCap:(three f).card<=95320)
 (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
 (deg: ∀ z∈S,(P z).natDegree<=wY)
 (van: ∀ z∈S,evalContact (ubu f.F z) (P z)=0)
 (many: ∀ z∈S,A6430<=(Az z).card)
 (agree: ∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
 (forced: ∀ z∈S,three f ⊆ Az z)
 (gapLo: ∀ z∈S,0<=G_val f.WF f.k (Az z))
 (gapHi: ∀ z∈S,G_val f.WF f.k (Az z)<=82300)
 (short:1000*(f.WF-5242874)+1300*(2*count f.k 0+count f.k 1)<=318339000+1197*count f.k 3):
 uj2 u₀ u₁ q S P Az\/
  (1000*(f.WF-5242874)+1275*(2*count f.k 0+count f.k 1)<=317447000+1200*count f.k 3):=by
 by_cases satisfied:1000*(f.WF-5242874)+1275*(2*count f.k 0+count f.k 1)<=317447000+1200*count f.k 3
 ·exact Or.inr satisfied
 let exc2:=Finset.univ.filter fun i:I=>f.k i=2/\i ∉ regular f
 have h3eq:(three f).card=count f.k 3:=rfl
 have hpart:count f.k 0+count f.k 1+count f.k 3+(regular f).card+exc2.card=2097152:=by
  have hp: ∀ i:I,
   (if f.k i=0 then 1 else 0)+(if f.k i=1 then 1 else 0) +
   (if f.k i=3 then 1 else 0)+(if i∈regular f then 1 else 0) +
   (if f.k i=2/\i ∉ regular f then 1 else 0)=1:=by
   intro i;have hk:=kcap i
   have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=>h (Finset.mem_filter.mp hr).2.1
   interval_cases hki:f.k i
   ·simp[notreg (by decide)]
   ·simp[notreg (by decide)]
   ·by_cases hr:i∈regular f<;>simp[hr]
   ·simp[notreg (by decide)]
  have hs:=Finset.sum_congr (s₁:=Finset.univ) rfl (fun i (_:i∈Finset.univ)=>hp i)
  simp only[Finset.sum_add_distrib,Finset.sum_ite,Finset.sum_const_zero,add_zero,
   Finset.sum_const,smul_eq_mul,mul_one,Finset.card_univ,BinaryLargeGap.index_card] at hs
  have hreg:(Finset.univ.filter fun i:I=>i∈regular f)=regular f:=by ext i;simp
  rw[hreg] at hs;exact hs
 by_cases hpass:ulO q (f.WF-5242874:ℕ) (count f.k 0) (count f.k 1) (count f.k 3) exc2.card
 ·left
  let H:=mixed q f.F
  let T:=456476138*q
  let W:=ufJ f
  have hWint:(W:ℤ)=
   15324*A6430-1+876*((regular f).card:ℤ) +
   0*(235920-((f.WF-5242874:ℕ):ℤ))+3546*(count f.k 3:ℤ):=by
   dsimp only[W,ufJ,A6430];rw[h3eq];omega
  have hWFint:((f.WF-5242874:ℕ):ℤ)+5242874=(f.WF:ℤ):=by omega
  have hp0:0<ueB q W f.WF 0 (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card:=by
   have he:=unk q hq false (f.WF-5242874:ℕ) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card hpart
   rw[ite_eq_right Bool.false_ne_true,<- hWint,zero_mul,hWFint] at he
   exact he.symm ▸ hpass.1
  have hp1:0<ueB q W f.WF (42*q) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card:=by
   have he:=unk q hq true (f.WF-5242874:ℕ) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card hpart
   rw[ite_eq_left rfl,<- hWint,hWFint] at he
   exact he.symm ▸ hpass.2
  have hpos:0<ueB q W f.WF H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card:=
   usC q W f.WF H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card
    (by rcases hq with rfl | rfl<;>decide) height hp0 hp1
  have hT:H<=T:=height.trans (Nat.mul_le_mul_right q (by decide))
  have hEvCap':exc2.card+3*count f.k 3<=285962:=by rw[<- h3eq];exact evCap
  have hRegLo:2097152-50000-285962<=(regular f).card:=by
   clear * - hpart hEvCap' short satisfied
   omega
  obtain ⟨hsr,hcr,hWle⟩:=usE f.WF (regular f).card (three f).card wfLo wfHi hRegLo
  have hrt:q*22891<=T+1:=by rcases hq with rfl | rfl<;>decide
  have hrc:q*22886<=T-H+1:=by rcases hq with rfl | rfl<;>omega
  have hloc (i:I):
   uc6 q T H (ucC f i) (f.k i)=
    (Fintype.card (Seeds (ucC f i) 4023 q T):ℤ) -
     Fintype.card (Seeds (ucC f i-f.k i) 4022 q (T-H)):=by
   have hd:ucC f i<=9435:=by unfold ucC;split_ifs<;>omega
   have hr1:q*(4023+2*ucC f i)<=T+1:=by rcases hq with rfl | rfl<;>omega
   have hr2:q*(4022+2*(ucC f i-f.k i))<=T-H+1:=by
    have:=Nat.sub_le (ucC f i) (f.k i)
    rcases hq with rfl | rfl<;>omega
   have a:=udb (ucC f i) 4023 q T hr1
   have b:=udb (ucC f i-f.k i) 4022 q (T-H) hr2
   unfold uc6;zify [hT] at a b;linarith only[a,b]
  have hlow:=(uki wY W 4023 q T 22891 (by decide) hsr).1
  have hhigh:=(uki wY (W-f.WF) 4022 q (T-H) 22886 (by decide) hcr).2
  have hse:=un8 W q T hsr hrt
  have hce:=un5 W f.WF q T H hWle hT hcr hrc
  let R:=↥(regular f)
  have hRcard:Fintype.card R=(regular f).card:=Fintype.card_coe _
  have hRdepth (r:R):ucC f r.val=8100:=by
   have hr:=(Finset.mem_filter.mp r.property).2.1
   simp[ucC,hr,r.property]
  have hTestsSum:
   (∑ r:R,Fintype.card (ubo.Tests (ucC f r.val) 4023 438 22891 (T+4023*H)))=
    (regular f).card*(feeRows 8100 4023 438 22891*(T+4023*H+1)):=by
   exact VxS 8100 4023 438 22891 (T+4023*H) (by decide)
    (by decide) _ (fun r:R=>ucC f r.val) hRcard hRdepth
  have hsurp:
   (∑ i:I,Fintype.card (Seeds (ucC f i) 4023 q T)) +
    (∑ r:R,Fintype.card (ubo.Tests (ucC f r.val) 4023 438 22891 (T+4023*H))) +
    Fintype.card (TotalSlots wY (W-wdeg wY f.F) 4022 q (T-mixed q f.F) (22891-5)) <
   Fintype.card (TotalSlots wY W 4023 q T 22891) +
    (∑ i:I,Fintype.card (Seeds (ucC f i-f.k i) 4022 q (T-H))):=by
   rw[hTestsSum,f.fw]
   have hlin:
    (linearDimension wY (W-f.WF) 4022 q (T-H) 22886 2:ℤ) +
     2*((∑ i:I,uc6 q T H (ucC f i) (f.k i)) +
     ((regular f).card:ℤ)*(feeRows 8100 4023 438 22891:ℤ)*((T:ℤ)+4023*H+1)) <
    (linearDimension wY W 4023 q T 22891 1:ℤ):=by
    rw[un7 f T H kcap]
    change (linearDimension 1048575 (W-f.WF) 4022 q (T-H) 22886 2:ℤ)+_ <
     (linearDimension 1048575 W 4023 q T 22891 1:ℤ)
    rw[hse,hce]
    unfold ueB at hpos
    dsimp only[T,H,W,exc2] at hpos ⊢
    linarith only[hpos]
   simp only[hloc,Finset.sum_sub_distrib,<- Nat.cast_sum] at hlin
   have hcast:(((regular f).card*(feeRows 8100 4023 438 22891*(T+4023*H+1)):ℕ):ℤ)=
    ((regular f).card:ℤ)*(feeRows 8100 4023 438 22891:ℤ)*((T:ℤ)+4023*H+1):=by
    push_cast;ring
   have h1:2*(Fintype.card (TotalSlots wY (W-f.WF) 4022 q (T-H) 22886):ℤ)<=
    (linearDimension wY (W-f.WF) 4022 q (T-H) 22886 2:ℤ):=by exact_mod_cast hhigh
   have h2:(linearDimension wY W 4023 q T 22891 1:ℤ)<=
    2*(Fintype.card (TotalSlots wY W 4023 q T 22891):ℤ):=by exact_mod_cast hlow
   zify at *;linarith only[hlin,hcast,h1,h2]
  obtain ⟨Q,E,qn,qd,exc,zcap,wt,ord,roots⟩:=usG
   (w:=wY) (W:=W) (WF:=f.WF) (s:=4023) (q:=q) (T:=T) (H:=H) (J:=22891)
   (by decide) (by decide) hT BinaryIRSProfile.domain (linePow u₀ u₁ q)
   (ubx.ugF u₀ u₁ q) f.k (ucC f) (ufg f)
   (Subtype.val:R->I) (fun _=>438) (regular f) 438
   (fun i hi=>⟨⟨i,hi⟩,rfl,rfl⟩)
   (fun i hi=>by
    by_cases hr:i∈regular f
    ·exact ⟨⟨i,hr⟩,rfl,by simp[ufg,hr]⟩
    ·exact (hi (by simp[ufg,hr])).elim)
   f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.fw.le f.lower f.lifted
   (urD f.F f.slope (f.degree 0) f.quartic) f.quartic f.degree f.ord f.exactOrd
   (fun r=>(Finset.mem_filter.mp r.property).2.1)
   (fun r=>(Finset.mem_filter.mp r.property).2.2) hsurp
  have hEcard:E.card<=2097152*(42*q):=by
   have hRle:Fintype.card R<=2097152:=by
    rw[hRcard];exact (Finset.card_le_univ _).trans (le_of_eq BinaryLargeGap.index_card)
   exact exc.trans (Nat.mul_le_mul hRle height)
  have hSeed: ∀ j a,((Q.coeff j).coeff a).natDegree<=456645104*q:=by
   intro j a
   have:T+4023*H<=456645104*q:=by dsimp only[T,H];omega
   exact (zcap j a).trans this
  have hWmax:ubm Q wY<=41559058379:=by
   have h1:ubm Q wY+876*(regular f).card<=
    W+4023*(f.WF-1048574):=by simpa only [show wY-1=1048574 by decide] using wt
   exact usF f.WF (regular f).card (three f).card (ubm Q wY) wfLo wfHi vCap h1
  have hRoot: ∀ z∈S,z ∉ E->BCHKSSubstitutionVanish.triEval Q z (P z)=0:=by
   intro z hz he
   exact roots z he (P z) (Az z) (deg z hz) (van z hz)
    (fun i=>by rw[udz];exact agree z hz i)
    (un6 f kcap wfLo wfHi (Az z) (many z hz) (forced z hz) (gapLo z hz))
  have hDef: ∀ z∈S,(ubm Q wY:ℤ) -
   (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(7662:ℤ)*((Az z).card-(A6430:ℤ))<=331092899:=by
   intro z hz
   have hsite (i:I):
    (15324:ℤ)+4023*ucU.charge (f.k i) +
     (if i∈three f then (3546:ℤ) else 0)<=
     lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):=by
    have o:=ord i;have hk:=kcap i
    have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=>h (Finset.mem_filter.mp hr).2.1
    unfold resultantOrder ucC at o;unfold ucU.charge
    rw[min_eq_left hk]
    interval_cases h:f.k i
    ·have nr:=notreg (by decide);simp[h,nr,three] at o ⊢;omega
    ·have nr:=notreg (by decide);simp[h,nr,three] at o ⊢;omega
    ·by_cases hr:i∈regular f<;>simp[h,hr,three] at o ⊢<;>omega
    ·have nr:=notreg (by decide);simp[h,nr,three] at o ⊢;omega
   have hsumL:=Finset.sum_le_sum (fun i (_:i∈Az z)=>hsite i)
   rw[Finset.sum_add_distrib,Finset.sum_add_distrib,<- Finset.sum_filter,
    Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr (forced z hz),
    Finset.sum_const,Finset.sum_const,<- Finset.mul_sum] at hsumL
   simp only[nsmul_eq_mul] at hsumL
   have hcg:=urQ f kcap (Az z)
   have hgg:=gapHi z hz
   rw[<- hcg] at hgg
   have hfl:wY-1<=f.WF:=f.lower
   have hintW:(ubm Q wY:ℤ)+876*((regular f).card:ℤ)<=
    (15324*A6430-1+876*((regular f).card:ℤ) +
     0*(235920-((f.WF-5242874:ℕ):ℤ))+3546*((three f).card:ℤ)) +
    4023*((f.WF:ℤ)-1048574):=by
    have:=Int.ofNat_le.mpr wt
    push_cast [Nat.cast_sub hfl] at this
    rw[hWint,<- h3eq,show ((wY-1:ℕ):ℤ)=1048574 by decide] at this
    linarith only[this]
   have hce:(∑ i∈Az z,ucU.charge (f.k i))=∑ i∈Az z,(2*(f.k i:ℤ)-1):=
    Finset.sum_congr rfl fun i _=>by unfold ucU.charge;rw[min_eq_left (kcap i)]
   rw[hce] at hsumL
   push_cast at hsumL hgg ⊢
   change _<=(331092899:ℤ)
   simp only [show (A6430:ℤ)=1476740 from rfl] at hintW ⊢
   linarith only[hintW,hsumL,hgg]
  exact ⟨Q,E,qn,qd.trans (by decide),hEcard,hSeed,hWmax,hRoot,hDef⟩
 ·right
  exact usD q hq (f.WF-5242874) (count f.k 0) (count f.k 1) (count f.k 3) exc2.card h3 vCap (by clear * - wfHi;omega) hpass
end Wr72
end ProximityPrize.SubmissionBinaryLower.ueX
end ProofsGateWr72
