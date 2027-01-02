import ProximityPrize.SubmissionBinaryLower.Ultra1X42Labels6430
import ProximityPrize.SubmissionBinaryLower.GroupOfLarge0X42Profiles6430
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
section
namespace ProximityPrize.SubmissionBinaryLower.ul9
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY)
open ubi ubw ucq ucZ
open ucK ucz uck LA
open udD (G_val)
open ubx (linePow)
open KW MX
open Fa BCHKSSubstitutionVanish
open Fe.Gl (tG)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
lemma uo3{a b:I->K}{q:ℕ}(f:Model a b q)(i:I):
  f.k i<=3:=
 bg7.uv1 (by decide) _ _ f.fc f.F f.eq f.irreducible f.slope f.degree (f.ord i)
structure bPa {u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)(Q:BiPoly (Polynomial K))(E:Finset K):Prop where
 exceptions:E.card<=63210000*q
 nonzero:Q≠0
 degree:Q.natDegree<=16899
 seed: ∀ j a,((Q.coeff j).coeff a).natDegree<=41843256*q
 aBS:tG Q wY <=
  acP (f.WF-5242874) (orderCount f.k 3)+1734*(f.WF-(wY-1))
 order: ∀ i,UL (depth (f.k i)) (f.k i) 1734 <=
  Da Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)
 roots: ∀ (z:K),z∉E->∀ (P:K[X])(Az:Finset I),P.natDegree<=wY ->
  evalContact (ubu f.F z) P=0 ->
  (∀ i,i∈Az↔P.eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z) ->
  1476421<=Az.card->(∀ i,f.k i=3->i∈Az) ->
  86001<=G_val f.WF f.k Az->triEval Q z P=0
lemma capture{m n:I->K}{q:ℕ}(x:q=1\/q=2)
  (f:Model m n q)(v:5242874<=f.WF)(p:f.WF<5872020)(C:5242874<=f.WF)(e:shortBand f.WF f.k)
  (height:mixed q f.F<=42*q)(charge:uc1.charge f<299640)
  (b:320964+2*orderCount f.k 3 <=
   f.WF-5242874+4*orderCount f.k 0+2*orderCount f.k 1):
  ∃ Q E,bPa f Q E:=by
 let H:=mixed q f.F
 let T:=41770428*q
 have w:H<=T:=height.trans (Nat.mul_le_mul_right q (by decide))
 have A:orderCount f.k 0+orderCount f.k 1<=297175+2*orderCount f.k 3:=by
  have s:=e.2
  change (uc1.exceptions f).card+3*orderCount f.k 3<299640 at charge
  omega
 obtain⟨R,sub,size⟩:=upB.hHb f charge 1500338 (by change orderCount f.k 0+orderCount f.k 1+1500338<=1797513+2*orderCount f.k 3;omega)
 have r (i:I)(p:i∈R):f.k i=2:=(Finset.mem_filter.mp (sub p)).2.1
 have c:=biK.u24 q H f.WF x height v f.k (uo3 f) e.2 b R size r
 obtain⟨Q,E,nonzero,degree,ecard,seed,aBS,order,root⟩:=
  upB.hQX f R sub size depth 1734 182 9963 T
   (acP (f.WF-5242874) (orderCount f.k 3)) (by decide) w (by decide) c
 have h:T+1734*H<=41843256*q:=by
  calc
   T+1734*H<=T+1734*(42*q):=Nat.add_le_add_left (Nat.mul_le_mul_left 1734 height) _
   _=_:=by unfold T;ring
 refine⟨Q,E,?_⟩
 constructor
 ·omega
 ·exact nonzero
 ·exact degree.trans (by decide)
 ·exact fun j a=>(seed j a).trans h
 ·exact aBS
 ·exact order
 ·intro z y P u B t g l d o
  exact root z y P u B t g (a5z f.WF v p f.k (uo3 f) u l d o)
end ProximityPrize.SubmissionBinaryLower.ul9
end
section
namespace ProximityPrize.SubmissionBinaryLower.ul9
open Og (aax)
def agV(q:ℕ):aax:=⟨true,464,1987484150,572,307,427539,4772611327,(if q=1 then 6757998325 else 11130773442),0,0⟩
lemma u1f(q:ℕ)(a:q=1\/q=2):
  uhe.ail 5957 16899 17763150289 149125733 q
   (41843256*q) (199900000000000000*q) (agV q)=true:=by
 rcases a with rfl | rfl<;>decide+kernel
end ProximityPrize.SubmissionBinaryLower.ul9
end
section
namespace ProximityPrize.SubmissionBinaryLower.ul9
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY)
open ubi ubw ucq ucZ ucK
open udD (G_val)
open ubx (A ufs linePow udz)
open ucb
open Fa BCHKSSubstitutionVanish
open Fe.Gl (tG)
open scoped Classical BigOperators
set_option maxRecDepth 6500
set_option maxHeartbeats 1950000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
lemma KT{e g:I->K}{q:ℕ}(x:q=1\/q=2)
  (f:Model e g q)(y:5242874<=f.WF)(w:f.WF<5872020)
  (height:mixed q f.F<=42*q)(charge:uc1.charge f<299640)
  (S:Finset K)(P:K->K[X])(Az:K->Finset I)
  (o: ∀ z∈S,Nonempty (Hz f z (P z) (Az z)))
  (v: ∀ z∈S,ufs e g (Az z))
  (L:5242874<=f.WF)(M:shortBand f.WF f.k)
  (s:f.WF-5242874+4*orderCount f.k 0+2*orderCount f.k 1<428920)
  (r: ∀ z∈S,86001<=G_val f.WF f.k (Az z)):
  S.card<=200000000000000000*q:=by
 by_cases b:S.Nonempty
 ·obtain⟨z₀,hz₀⟩:=b
  let d (z:K)(hz:z∈S):Hz f z (P z) (Az z):=Classical.choice (o z hz)
  have u (z:K)(hz:z∈S):(P z).natDegree<=wY:=
   (d z hz).message ▸ (d z hz).D.hPdeg
  have B (z:K)(hz:z∈S):evalContact (ubu f.F z) (P z)=0:=by
   rw[<- (d z hz).message,<- (d z hz).aed]
   unfold lY.kA.F
   exact(d z hz).D.hFvan
  have m (z:K)(hz:z∈S):A<=(Az z).card:=
   (d z hz).fitSet ▸ (d z hz).D.hAz_card
  have l (z:K)(hz:z∈S)(i:I):
    i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=e i+z^q*g i:=by
   rw[<- (d z hz).fitSet,(d z hz).fullFits,(d z hz).message,(d z hz).received]
  have c (z:K)(hz:z∈S)(i:I)(h:f.k i=3):i∈Az z:=by
   rw[<- (d z hz).fitSet]
   exact(d z hz).forcedFits i ((d z hz).orders ▸ h)
  have N:orderCount f.k 3<=99880:=by
   change (uc1.exceptions f).card+3*orderCount f.k 3<299640 at charge
   omega
  have t:=uo3 f
  have n:=u2k f.WF y f.k t (Az z₀) (m z₀ hz₀) (c z₀ hz₀) (r z₀ hz₀)
  obtain⟨Q,E,cert⟩:=capture x f y w L M height charge n
  have a (z:K)(hz:z∈S\E):z∈S:=(Finset.mem_sdiff.mp hz).1
  have G (z:K)(hm:z∈S\E):triEval Q z (P z)=0:=by
   have hz:=a z hm
   exact cert.roots z (Finset.mem_sdiff.mp hm).2 (P z) (Az z) (u z hz) (B z hz)
    (fun i=>by rw[udz];exact l z hz i) (m z hz) (c z hz) (r z hz)
  have j (z:K)(hz:z∈S):
    (tG Q wY:ℤ) -
     (∑ i∈Az z,(Da Q (BinaryIRSProfile.domain i) (linePow e g q i):ℤ)) +
     2*(5957:ℤ)*((Az z).card-(A:ℤ))<=149125733:=
   arE f.WF _ y w f.k (Az z) _ cert.aBS
    (r z hz) (bOH f.k t (Az z) (c z hz) _ cert.order)
  have p:adN e g q (S\E) P Az (199900000000000000*q):=
   .lineOrder Q 5957 16899 (41843256*q) 17763150289 149125733 (agV q)
    (u1f q x) cert.nonzero cert.degree cert.seed
    (bOw f.WF _ _ w N cert.aBS) G (fun z hz=>j z (a z hz))
  have H:=p.card_le x (fun z hz=>u z (a z hz)) (fun z hz=>m z (a z hz))
   (fun z hz=>l z (a z hz)) (fun z hz=>v z (a z hz))
  have C:S.card<=(S\E).card+E.card:=Finset.card_le_card_sdiff_add_card
  have J:=cert.exceptions
  omega
 ·rw[Finset.not_nonempty_iff_eq_empty.mp b,Finset.card_empty]
  exact Nat.zero_le _
end ProximityPrize.SubmissionBinaryLower.ul9
end
section
namespace ProximityPrize.SubmissionBinaryLower.uwQ
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY)
open ubi ubw ucz Sf lK
open KW LG
open BE (jS)
open scoped BigOperators Classical
set_option maxHeartbeats 1950000
set_option maxRecDepth 6500
local notation "I" => BinaryIRSProfile.Index
def depth(k:ℕ):ℕ:=
 if k=0 then 5029 else if k=1 then 4269 else if k=2 then 3509 else 3778
def acP(t v:ℕ):ℕ:=10613131217+2058*v-760*t
noncomputable def orderCount (k:I->ℕ)(j:ℕ):ℕ:=
 (Finset.univ.filter fun i=>k i=j).card
lemma uoZ(t v:ℕ)(a:t<=629145):
  (acP t v:ℤ)=10613131217-760*(t:ℤ)+2058*(v:ℤ):=by
 unfold acP
 rw[Nat.cast_sub (by omega)]
 push_cast
 ring
private lemma uj1(w s n:ℕ):
  ae3 w s n =
   (oN w s n n 0,oN w s n n 1,
    oN w s n n 3,oN w s n n 4):=by
 have a: ∀ d∈Finset.range n,
   azb w s d =
    (ukP w s n d 0,ukP w s n d 1,
     ukP w s n d 3,ukP w s n d 4):=by
  intro d b
  have g:d<n:=Finset.mem_range.mp b
  have c:jS n d=0:=Nat.sub_eq_zero_of_le (Nat.le_of_lt g)
  have e:sL s n d=aM2 s d:=by
   simp[sL,aM2,c]
  have f:uqr w s n d=a5g w s d:=by
   simp[uqr,usn,a5g,c,e,aM2,
    Nat.mul_comm]
  simp[azb,ukP,e,f]
 have h:(ae3 w s n).1=oN w s n n 0:=by
  unfold ae3 oN
  change (AddMonoidHom.fst ℕ (ℕ×ℕ×ℕ)) (∑ d∈Finset.range n,azb w s d)=_
  rw[map_sum,Finset.sum_apply]
  exact Finset.sum_congr rfl (fun d b=>by rw[a d b];rfl)
 have j:(ae3 w s n).2.1=oN w s n n 1:=by
  unfold ae3 oN
  change ((AddMonoidHom.fst ℕ (ℕ×ℕ)).comp (AddMonoidHom.snd ℕ (ℕ×ℕ×ℕ)))
   (∑ d∈Finset.range n,azb w s d)=_
  rw[map_sum,Finset.sum_apply]
  exact Finset.sum_congr rfl (fun d b=>by rw[a d b];rfl)
 have k:(ae3 w s n).2.2.1=oN w s n n 3:=by
  unfold ae3 oN
  change ((AddMonoidHom.fst ℕ ℕ).comp ((AddMonoidHom.snd ℕ (ℕ×ℕ)).comp
   (AddMonoidHom.snd ℕ (ℕ×ℕ×ℕ)))) (∑ d∈Finset.range n,azb w s d)=_
  rw[map_sum,Finset.sum_apply]
  exact Finset.sum_congr rfl (fun d b=>by rw[a d b];rfl)
 have l:(ae3 w s n).2.2.2=oN w s n n 4:=by
  unfold ae3 oN
  change ((AddMonoidHom.snd ℕ ℕ).comp ((AddMonoidHom.snd ℕ (ℕ×ℕ)).comp
   (AddMonoidHom.snd ℕ (ℕ×ℕ×ℕ)))) (∑ d∈Finset.range n,azb w s d)=_
  rw[map_sum,Finset.sum_apply]
  exact Finset.sum_congr rfl (fun d b=>by rw[a d b];rfl)
 ext<;>assumption
private lemma uut:
  rankKerD 5029 1524=33309538415/\tH 5029 1524=129495346243355:=
 oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private lemma uuu:
  rankKerD 4269 1524=23418689035/\tH 4269 1524=79299953487195:=
 oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private lemma uuv:
  rankKerD 3509 1524=15288942055/\tH 3509 1524=44140853022235:=
 oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private lemma uuw:
  rankKerD 3778 1524=17965090169/\tH 3778 1524=55034089536767:=
 oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private lemma uuH:
  rankKerD 5029 1523=33290746215/\tH 5029 1523=129409958049395:=
 oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private lemma uuI:
  rankKerD 4268 1523=23393958718/\tH 4268 1523=79191973898305:=
 oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private lemma uuJ:
  rankKerD 3507 1523=15261752908/\tH 3507 1523=44036459027447:=
 oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private lemma uuK:
  rankKerD 3775 1523=17924366274/\tH 3775 1523=54867173372551:=
 oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private def LU(q T H k:ℕ):ℤ:=
 (rankKerD (depth k) 1524:ℤ)*((T:ℤ)+1)-q*tH (depth k) 1524 -
  ((rankKerD (depth k-k) 1523:ℤ)*((T:ℤ)-H+1) -
   q*tH (depth k-k) 1523)
private def aJF(q T H:ℕ)(n₀ n₁ v:ℤ):ℤ:=
 let c:=LU q T H 2
 2097152*c+n₀*(LU q T H 0-c)+n₁*(LU q T H 1-c) +
  v*(LU q T H 3-c)
private lemma u2F(q T H:ℕ)(k:I->ℕ)(cap: ∀ i,k i<=3):
  (∑ i,LU q T H (k i)) =
   aJF q T H (orderCount k 0) (orderCount k 1) (orderCount k 3):=by
 let c:=LU q T H 2
 have a (i:I):
   LU q T H (k i) =
   c+(if k i=0 then LU q T H 0-c else 0) +
    (if k i=1 then LU q T H 1-c else 0) +
    (if k i=3 then LU q T H 3-c else 0):=by
  have b:=cap i
  interval_cases k i<;>simp[c]
 simp only[a,Finset.sum_add_distrib,<- Finset.sum_filter,
  Finset.sum_const,nsmul_eq_mul,Finset.card_univ,BinaryIRSProfile.card_index,
  orderCount,aJF,c]
 rfl
namespace biK
private lemma u3A:
  oN 1048575 1524 9884 1524 =
   ![1162050,1179868100,0,1237179603023450,1413477696454291625,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private lemma u3B:
  oN 1048575 1524 9884 9884 =
   ![13906870,73869946880,0,77458169251394270,513973011850078044905,0,0,0]:=by
 apply Iq 1048575 1524 9884 1524 4180 0 1525 0 1524 0 0 (by decide) _ _ u3A
 ·intro j a
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma Vi:
  ae3 1048575 1524 9884 =
   (13906870,73869946880,77458169251394270,513973011850078044905):=by
 rw[uj1,u3B];rfl
private lemma u1n:
  oN 1048575 1523 9879 1523 =
   ![1160526,1177547048,0,1234745807083076,1409771025237102023,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private lemma u1o:
  oN 1048575 1523 9879 9879 =
   ![13890892,73746996342,0,77329246409546964,512856941053620785589,0,0,0]:=by
 apply Iq 1048575 1523 9879 1523 4178 0 1524 0 1523 0 0 (by decide) _ _ u1n
 ·intro j a
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma VA:
  ae3 1048575 1523 9879 =
   (13890892,73746996342,77329246409546964,512856941053620785589):=by
 rw[uj1,u1o];rfl
private def aHb(q T:ℕ)(W:ℤ):ℤ:=
 (W+1)*(((T:ℤ)+1)*13906870-q*73869946880) -
  (((T:ℤ)+1)*77458169251394270-q*513973011850078044905)
private def aG8(q T H:ℕ)(W WF:ℤ):ℤ:=
 (W-WF+2)*(((T:ℤ)-H+1)*13890892-q*73746996342) -
  (((T:ℤ)-H+1)*77329246409546964-q*512856941053620785589)
private def ay2(q H:ℕ)(W WF n₀ n₁ v:ℤ):ℤ:=
 let T:=28183874*q
 aHb q T W-aG8 q T H W WF-2*aJF q T H n₀ n₁ v
private lemma uuN(q:ℕ)(k:q=1\/q=2)(a:Bool)
  (t n₀ n₁ v:ℕ)(f:t<=327799)(e:0<=t)(g:331064+2*v<=t+4*n₀+2*n₁):
  0 < ay2 q ((if a then 42 else 0)*q)
   (10613131217-760*(t:ℤ)+2058*(v:ℤ)) ((t:ℤ)+5242874) n₀ n₁ v:=by
 have b:(t:ℤ)<=327799:=by exact_mod_cast f
 have j:(0:ℤ)<=(t:ℤ):=by exact_mod_cast e
 have h:331064+2*(v:ℤ)<=(t:ℤ)+4*(n₀:ℤ)+2*(n₁:ℤ):=by
  exact_mod_cast g
 have c:0<=(n₀:ℤ):=by positivity
 have d:0<=(n₁:ℤ):=by positivity
 have l:0<=(v:ℤ):=by positivity
 rcases k with rfl | rfl<;>cases a<;>
  norm_num[ay2,aHb,aG8,aJF,LU,depth,
   uut.1,uut.2,uuu.1,uuu.2,uuv.1,
   uuv.2,uuw.1,uuw.2,uuH.1,uuH.2,
   uuI.1,uuI.2,uuJ.1,uuJ.2,
   uuK.1,uuK.2]<;>
  linarith only[j,b,h,c,d,l]
private lemma u2O(q H:ℕ)(g:q=1\/q=2)(height:H<=42*q)
  (t n₀ n₁ v:ℕ)(j:t<=629145)(b:t<=327799)(a:0<=t)(c:331064+2*v<=t+4*n₀+2*n₁):
  0 < ay2 q H (acP t v) (t+5242874:ℕ) n₀ n₁ v:=by
 let M:=fun H=>ay2 q H (acP t v) (t+5242874:ℕ) n₀ n₁ v
 have k:0<M 0:=by
  simpa only[M,uoZ t v j,Nat.cast_add,Nat.cast_ofNat,Bool.false_eq_true,
   ite_false,zero_mul] using uuN q g false t n₀ n₁ v b a c
 have l:0<M (42*q):=by
  simpa only[M,uoZ t v j,Nat.cast_add,Nat.cast_ofNat,ite_true] using
   uuN q g true t n₀ n₁ v b a c
 have m:(42*(q:ℤ))*M H =
   (42*(q:ℤ)-H)*M 0+(H:ℤ)*M (42*q):=by
  unfold M ay2 aHb aG8 aJF LU
  push_cast
  ring
 have d:0<=42*(q:ℤ)-H:=by omega
 have e:0<=(H:ℤ):=by positivity
 have o:0<42*(q:ℤ):=by omega
 have n:0<(42*(q:ℤ)-H)*M 0+(H:ℤ)*M (42*q):=by
  rcases(show 0<(H:ℤ)\/0<42*(q:ℤ)-H by omega) with h | h
  ·exact add_pos_of_nonneg_of_pos (mul_nonneg d k.le) (mul_pos h l)
  ·exact add_pos_of_pos_of_nonneg (mul_pos h k) (mul_nonneg e l.le)
 have f:0<(42*(q:ℤ))*M H:=by rw[m];exact n
 exact pos_of_mul_pos_right f o.le
private lemma upv(W q T:ℕ)(a:1048575*9883<=W)(r:q*9883<=T+1):
  (aay 1048575 W 1524 q T 9883 1:ℤ)=aHb q T W:=by
 have h:=ulF 1048575 W 1524 q T 9883 1 (by decide) (by decide) a r
 dsimp only at h
 rw[Vi] at h
 dsimp only at h
 zify at h
 unfold aHb
 linear_combination h
private lemma upn(W WF q T H:ℕ)(a:WF<=W)(b:H<=T)
  (c:1048575*9878<=W-WF)(r:q*9878<=T-H+1):
  (aay 1048575 (W-WF) 1523 q (T-H) 9878 2:ℤ) =
   aG8 q T H W WF:=by
 have h:=ulF 1048575 (W-WF) 1523 q (T-H) 9878 2
  (by decide) (by decide) c r
 dsimp only at h
 rw[VA] at h
 dsimp only at h
 zify [a,b] at h
 unfold aG8
 linear_combination h
lemma u24(q H WF:ℕ)(f:q=1\/q=2)(height:H<=42*q)
  (t:5242874<=WF)(y:5242874<=WF)(x:WF<5570674)(k:I->ℕ)(cap: ∀ i,k i<=3)
  (j:331064+2*orderCount k 3<=WF-5242874+4*orderCount k 0+2*orderCount k 1):
  let W:=acP (WF-5242874) (orderCount k 3)
  let T:=28183874*q
  (∑ i,Fintype.card (FC (depth (k i)) 1524 q T)) +
    Fintype.card (Tg wY (W-WF) 1523 q (T-H) 9878) <
   Fintype.card (Tg wY W 1524 q T 9883) +
    ∑ i,Fintype.card (FC (depth (k i)-k i) 1523 q (T-H)):=by
 dsimp only
 let W:=acP (WF-5242874) (orderCount k 3)
 let T:=28183874*q
 change (∑ i,Fintype.card (FC (depth (k i)) 1524 q T)) +
   Fintype.card (Tg wY (W-WF) 1523 q (T-H) 9878) <
  Fintype.card (Tg wY W 1524 q T 9883) +
   ∑ i,Fintype.card (FC (depth (k i)-k i) 1523 q (T-H))
 have r:H<=T:=height.trans (Nat.mul_le_mul_right q (by decide))
 have g:1048575*9883<=W:=by dsimp[W,acP];omega
 have c:1048575*9878<=W-WF:=by dsimp[W,acP];omega
 have l:WF<=W:=by omega
 have p:q*9883<=T+1:=by unfold T;rcases f with rfl | rfl<;>decide
 have m:q*9878<=T-H+1:=by unfold T;rcases f with rfl | rfl<;>omega
 have e (i:I):
   LU q T H (k i) =
    (Fintype.card (FC (depth (k i)) 1524 q T):ℤ) -
     Fintype.card (FC (depth (k i)-k i) 1523 q (T-H)):=by
  have w:depth (k i)<=5029:=by unfold depth;split_ifs<;>decide
  have v:=Nat.sub_le (depth (k i)) (k i)
  have o:q*(1524+2*depth (k i))<=T+1:=by
   unfold T;rcases f with rfl | rfl<;>omega
  have n:q*(1523+2*(depth (k i)-k i))<=T-H+1:=by
   unfold T;rcases f with rfl | rfl<;>omega
  have a:=TB _ _ _ _ o
  have b:=TB _ _ _ _ n
  unfold LU
  zify [r] at a b
  linarith only[a,b]
 have u:=(uki 1048575 W 1524 q T 9883 (by decide) g).1
 have s:=(uki 1048575 (W-WF) 1523 q (T-H) 9878 (by decide) c).2
 have h:=u2O q H f height (WF-5242874) (orderCount k 0) (orderCount k 1)
  (orderCount k 3) (by omega) (by omega) (by omega) j
 rw[Nat.sub_add_cancel t] at h
 change 0 < ay2 q H W WF (orderCount k 0) (orderCount k 1) (orderCount k 3) at h
 have d:(aay 1048575 (W-WF) 1523 q (T-H) 9878 2:ℤ) +
   2*(∑ i,LU q T H (k i))<(aay 1048575 W 1524 q T 9883 1:ℤ):=by
  rw[upv W q T g p,upn W WF q T H l r c m,
   u2F q T H k cap]
  unfold ay2 at h
  dsimp only[T]
  linarith only[h]
 simp only[e,Finset.sum_sub_distrib,<- Nat.cast_sum] at d
 change (∑ i,Fintype.card (FC (depth (k i)) 1524 q T)) +
   Fintype.card (Tg 1048575 (W-WF) 1523 q (T-H) 9878) <
  Fintype.card (Tg 1048575 W 1524 q T 9883) +
   ∑ i,Fintype.card (FC (depth (k i)-k i) 1523 q (T-H))
 omega
end biK
end ProximityPrize.SubmissionBinaryLower.uwQ
end
section
namespace ProximityPrize.SubmissionBinaryLower.uwQ
open ubl (wY)
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open udD (G_val)
open ucU (charge)
open MX (UL)
open scoped BigOperators Classical
set_option maxRecDepth 6500
local notation "I" => BinaryIRSProfile.Index
private lemma uqT(k:I->ℕ)(Az:Finset I)(j:ℕ)(c:ℤ):
  (∑ i∈Az,if k i=j then c else 0)=((Az.filter fun i=>k i=j).card:ℤ)*c:=by
 rw[<- Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
private lemma urF(k:I->ℕ)(Az:Finset I)(a: ∀ i,k i=3->i∈Az):
  Az.filter (fun i=>k i=3)=Finset.univ.filter (fun i=>k i=3):=by
 ext i
 simp only[Finset.mem_filter,Finset.mem_univ,true_and]
 exact⟨And.right,fun h=>⟨a i h,h⟩⟩
lemma upq(WF:ℕ)(k:I->ℕ)(Az:Finset I):
  G_val WF k Az=(WF:ℤ)-1048574 - ∑ i∈Az,charge (k i):=by
 have a:(∑ i∈Az,charge (k i)) =
   (((Az.filter fun i=>k i=1).card+3*(Az.filter fun i=>k i=2).card +
    5*(Az.filter fun i=>3<=k i).card:ℕ):ℤ) -
   ((Az.filter fun i=>k i=0).card:ℤ):=by
  have b (i:I):charge (k i)=(if k i=1 then (1:ℤ) else 0) +
    (if k i=2 then 3 else 0)+(if 3<=k i then 5 else 0)-(if k i=0 then 1 else 0):=by
   unfold charge
   split_ifs<;>omega
  simp only[b,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_ite,
   Finset.sum_const_zero,add_zero,Finset.sum_const,nsmul_eq_mul]
  push_cast
  ring
 unfold G_val
 rw[a,show ((wY-1:ℕ):ℤ)=1048574 by decide]
 ring
lemma u2k(WF:ℕ)(m:5242874<=WF)(k:I->ℕ)(cap: ∀ i,k i<=3)
  (Az:Finset I)(l:1476421<=Az.card)(b: ∀ i,k i=3->i∈Az)
  (e:96101<=G_val WF k Az):
  331064+2*orderCount k 3<=WF-5242874+4*orderCount k 0+2*orderCount k 1:=by
 have d (i:I):charge (k i)=3-(if k i=0 then 4 else 0) -
   (if k i=1 then 2 else 0)+(if k i=3 then 2 else 0):=by
  have h:=cap i
  interval_cases hki:k i<;>norm_num[charge]
 have c:(∑ i∈Az,charge (k i)) =
   3*(Az.card:ℤ)-4*((Az.filter fun i=>k i=0).card:ℤ) -
    2*((Az.filter fun i=>k i=1).card:ℤ)+2*(orderCount k 3:ℤ):=by
  simp only[d,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,
   uqT,urF k Az b,orderCount]
  ring
 have a (j:ℕ):(Az.filter fun i=>k i=j).card<=orderCount k j:=by
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
 have f:=a 0
 have g:=a 1
 rw[upq,c] at e
 omega
lemma fu2(WF:ℕ)(m:5242874<=WF)(k:I->ℕ)(cap: ∀ i,k i<=3)
  (Az:Finset I)(l:1476421<=Az.card)(b: ∀ i,k i=3->i∈Az)
  (c:WF-5242874+4*orderCount k 0+2*orderCount k 1<428920):
  G_val WF k Az<=193956:=by
 have e (i:I):charge (k i)=3-(if k i=0 then 4 else 0) -
   (if k i=1 then 2 else 0)+(if k i=3 then 2 else 0):=by
  have h:=cap i
  interval_cases hki:k i<;>norm_num[charge]
 have d:(∑ i∈Az,charge (k i)) =
   3*(Az.card:ℤ)-4*((Az.filter fun i=>k i=0).card:ℤ) -
    2*((Az.filter fun i=>k i=1).card:ℤ)+2*(orderCount k 3:ℤ):=by
  simp only[e,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,
   uqT,urF k Az b,orderCount]
  ring
 have a (j:ℕ):(Az.filter fun i=>k i=j).card<=orderCount k j:=by
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
 have f:=a 0
 have g:=a 1
 rw[upq,d]
 omega
lemma a5z(WF:ℕ)(j:5242874<=WF)(g:WF<5872020)
  (k:I->ℕ)(cap: ∀ i,k i<=3)
  (Az:Finset I)(e:1476421<=Az.card)(a: ∀ i,k i=3->i∈Az)
  (c:96101<=G_val WF k Az):
  acP (WF-5242874) (orderCount k 3) < ∑ i∈Az,2*depth (k i):=by
 have b (i:I):((2*depth (k i):ℕ):ℤ) =
   9298-760*charge (k i)+(if k i=3 then 2058 else 0):=by
  have h:=cap i
  interval_cases hki:k i<;>norm_num[charge,depth]
 have d:((∑ i∈Az,2*depth (k i):ℕ):ℤ) =
   9298*(Az.card:ℤ)-760*(∑ i∈Az,charge (k i))+2058*(orderCount k 3:ℤ):=by
  rw[Nat.cast_sum]
  simp only[b,Finset.sum_add_distrib,Finset.sum_sub_distrib,
   Finset.sum_const,nsmul_eq_mul,<- Finset.mul_sum,uqT,urF k Az a,orderCount]
  ring
 have f:=uoZ (WF-5242874) (orderCount k 3) (by omega)
 rw[upq] at c
 omega
lemma bOH(k:I->ℕ)(cap: ∀ i,k i<=3)
  (Az:Finset I)(a: ∀ i,k i=3->i∈Az)(b:I->ℕ)
  (c: ∀ i,UL (depth (k i)) (k i) 1524<=b i):
  9298*(Az.card:ℤ)+764*(∑ i∈Az,charge (k i))+2058*(orderCount k 3:ℤ) <=
   ∑ i∈Az,(b i:ℤ):=by
 have d (i:I):9298+764*charge (k i)+(if k i=3 then 2058 else 0) <=
   (b i:ℤ):=by
  have h:(UL (depth (k i)) (k i) 1524:ℤ)<=(b i:ℤ):=by
   exact_mod_cast c i
  have e:=cap i
  interval_cases hki:k i<;>norm_num[charge,depth,UL] at h ⊢<;>exact h
 have h:=Finset.sum_le_sum (s:=Az) (fun i _=>d i)
 simp only[Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,<- Finset.mul_sum,
  uqT,urF k Az a] at h
 rw[orderCount,mul_comm 9298 (Az.card:ℤ),mul_comm 2058]
 exact h
lemma bOw(WF v W:ℕ)(b:WF<5872020)(c:v<=99880)
  (a:W<=acP (WF-5242874) v+1524*(WF-(wY-1))):
  W<=17691464237:=by
 change W<=acP (WF-5242874) v+1524*(WF-1048574) at a
 unfold acP at a
 omega
lemma arE(WF W:ℕ)(h:5242874<=WF)(g:WF<5872020)
  (k:I->ℕ)(Az:Finset I)(b:I->ℕ)
  (d:W<=acP (WF-5242874) (orderCount k 3)+1524*(WF-(wY-1)))
  (a:G_val WF k Az<=193956)
  (c:9298*(Az.card:ℤ)+764*(∑ i∈Az,charge (k i))+2058*(orderCount k 3:ℤ) <=
   ∑ i∈Az,(b i:ℤ)):
  (W:ℤ)-(∑ i∈Az,(b i:ℤ))+2*(4649:ℤ)*((Az.card:ℤ)-1476421) <=
   221219143:=by
 have f:=a
 rw[upq] at f
 have e:=uoZ (WF-5242874) (orderCount k 3) (by omega)
 change W<=_+1524*(WF-1048574) at d
 omega
end ProximityPrize.SubmissionBinaryLower.uwQ
end
section
namespace ProximityPrize.SubmissionBinaryLower.uwQ
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY)
open ubi ubw ucq ucZ
open ucK ucz uck LA
open udD (G_val)
open ubx (linePow)
open KW MX
open Fa BCHKSSubstitutionVanish
open Fe.Gl (tG)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
lemma uo3{a b:I->K}{q:ℕ}(f:Model a b q)(i:I):
  f.k i<=3:=
 bg7.uv1 (by decide) _ _ f.fc f.F f.eq f.irreducible f.slope f.degree (f.ord i)
structure bPa {u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)(Q:BiPoly (Polynomial K)):Prop where
 nonzero:Q≠0
 degree:Q.natDegree<=15980
 seed: ∀ j a,((Q.coeff j).coeff a).natDegree<=28247882*q
 aBS:tG Q wY <=
  acP (f.WF-5242874) (orderCount f.k 3)+1524*(f.WF-(wY-1))
 order: ∀ i,UL (depth (f.k i)) (f.k i) 1524 <=
  Da Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)
 roots: ∀ (z:K)(P:K[X])(Az:Finset I),P.natDegree<=wY ->
  evalContact (ubu f.F z) P=0 ->
  (∀ i,i∈Az↔P.eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z) ->
  1476421<=Az.card->(∀ i,f.k i=3->i∈Az) ->
  96101<=G_val f.WF f.k Az->triEval Q z P=0
lemma capture{d e:I->K}{q:ℕ}(S:q=1\/q=2)
  (f:Model d e q)(L:5242874<=f.WF)(O:f.WF<5872020)(R:5242874<=f.WF)(y:f.WF<5570674)
  (height:mixed q f.F<=42*q)
  (g:331064+2*orderCount f.k 3 <=
   f.WF-5242874+4*orderCount f.k 0+2*orderCount f.k 1):
  ∃ Q,bPa f Q:=by
 let H:=mixed q f.F
 let T:=28183874*q
 let W:=acP (f.WF-5242874) (orderCount f.k 3)
 let m:=fun i=>depth (f.k i)
 let JB:=W/(wY-1)
 have M:H<=T:=height.trans (Nat.mul_le_mul_right q (by decide))
 have c:=biK.u24 q H f.WF S height L R y f.k (uo3 f) g
 change (∑ i,Fintype.card (FC (m i) 1524 q T)) +
   Fintype.card (Tg wY (W-f.WF) 1523 q (T-H) 9878) <
  Fintype.card (Tg wY W 1524 q T 9883) +
   ∑ i,Fintype.card (FC (m i-f.k i) 1523 q (T-H)) at c
 have o:Fintype.card (akd Empty 1524 JB T H Empty.elim)=0:=by
  simp only[akd,Fintype.card_sigma,Fintype.sum_empty]
 have n:
   Fintype.card (alu Empty 1524 JB T H Empty.elim Empty.elim)=0:=by
  simp only[alu,Fintype.card_sigma,Fintype.sum_empty]
 have l:
   (∑ i,Fintype.card (FC (m i) 1524 q T)) +
    (∑ r:Empty,Fintype.card (DG.acV (m (r.elim:I))
     1524 (r.elim:ℕ) 9883 (T+1524*H))) +
    Fintype.card (akd Empty 1524 JB T H Empty.elim) +
    Fintype.card (Tg wY (W-wdeg wY f.F) 1523 q (T-mixed q f.F) 9878) <
   Fintype.card (Tg wY W 1524 q T 9883) +
    (∑ i,Fintype.card (FC (m i-f.k i) 1523 q (T-H))) +
    Fintype.card (alu Empty 1524 JB T H Empty.elim Empty.elim):=by
  rw[o,n,f.fw]
  simpa only[Finset.sum_empty,Finset.univ_eq_empty,add_zero] using c
 obtain⟨u,v,proper,total,primary,regular,_⟩:=
  udj.interpolate (w:=wY) (W:=W) (WF:=f.WF)
   (s:=1524) (q:=q) (T:=T) (H:=H) (J:=9883) (JB:=JB)
   (by decide) (by decide) M (le_refl JB)
   BinaryIRSProfile.domain (linePow d e q) (ubx.ugF d e q)
   f.k m (Empty.elim:Empty->I) (Empty.elim:Empty->I) Empty.elim Empty.elim
   f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.lifted
   (urD f.F f.slope (f.degree 0) f.quartic) f.degree f.ord f.exactOrd
   Empty.elim Empty.elim Empty.elim (fun r=>r.elim) (fun r=>r.elim)
   (fun r=>r.elim) (fun r=>r.elim) l
 have b:=udj.uq4 f.F (source q T u) 1524 9883
  (f.degree 0) f.quartic.le total
 obtain⟨Q,E,nonzero,degree,ecard,seed,aBS,order,root⟩:=
  urR
   (w:=wY) (W:=W) (WF:=f.WF) (s:=1524) (q:=q) (T:=T) (H:=H)
   (J:=9883) (by decide) (by decide)
   BinaryIRSProfile.domain (linePow d e q)
   (Empty.elim:Empty->I) (Empty.elim:Empty->I)
   ∅ 0 f.k m (fun _=>0) Empty.elim Empty.elim Empty.elim
   (fun _ h=>(Finset.notMem_empty _ h).elim) (fun _ h=>(h rfl).elim)
   f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.fw.le f.lower f.quartic f.ord
   (fun r=>r.elim) (fun r=>r.elim) u v proper b primary regular
   Empty.elim (fun r=>r.elim) (fun r=>r.elim)
 have N:E = ∅ :=by
  apply Finset.card_eq_zero.mp
  simpa only[Fintype.card_empty,zero_mul,nonpos_iff_eq_zero] using ecard
 have x:T+1524*H<=28247882*q:=by
  calc
   T+1524*H<=T+1524*(42*q):=Nat.add_le_add_left (Nat.mul_le_mul_left 1524 height) _
   _=_:=by unfold T;ring
 refine⟨Q, ?_⟩
 constructor
 ·exact nonzero
 ·exact degree.trans (by decide)
 ·exact fun j a=>(seed j a).trans x
 ·simpa only[Nat.mul_zero,zero_mul,Nat.add_zero] using aBS
 ·intro i
  simpa only[Finset.notMem_empty,ite_false,Nat.add_zero] using order i
 ·intro z P G U D t B p C
  have A:=a5z f.WF L O f.k (uo3 f) G B p C
  apply root z (by simp[N]) P G U D t
  simp only[Nat.mul_zero]
  rw[<- Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
  exact A
end ProximityPrize.SubmissionBinaryLower.uwQ
end
section
namespace ProximityPrize.SubmissionBinaryLower.uwQ
open Og (aax)
def agV(q:ℕ):aax:=⟨true,688,2051166624,552,228,427618,7070933908,(if q=1 then 9120003380 else 14705622126),0,0⟩
lemma u1f(q:ℕ)(a:q=1\/q=2):
  uhe.ail 4649 15980 17691464237 221219143 q
   (28247882*q) (200000000000000000*q) (agV q)=true:=by
 rcases a with rfl | rfl<;>decide+kernel
end ProximityPrize.SubmissionBinaryLower.uwQ
end
section
namespace ProximityPrize.SubmissionBinaryLower.uwQ
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY)
open ubi ubw ucq ucZ ucK
open udD (G_val)
open ubx (A ufs linePow udz)
open ucb
open Fa BCHKSSubstitutionVanish
open Fe.Gl (tG)
open scoped Classical BigOperators
set_option maxRecDepth 6500
set_option maxHeartbeats 1950000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
lemma KT{c e:I->K}{q:ℕ}(x:q=1\/q=2)
  (f:Model c e q)(u:5242874<=f.WF)(w:f.WF<5872020)
  (height:mixed q f.F<=42*q)(charge:uc1.charge f<299640)
  (S:Finset K)(P:K->K[X])(Az:K->Finset I)
  (o: ∀ z∈S,Nonempty (Hz f z (P z) (Az z)))
  (v: ∀ z∈S,ufs c e (Az z))
  (C:5242874<=f.WF)(E:f.WF<5570674)
  (l:f.WF-5242874+4*orderCount f.k 0+2*orderCount f.k 1<428920)
  (t: ∀ z∈S,96101<=G_val f.WF f.k (Az z)):
  S.card<=200000000000000000*q:=by
 by_cases b:S.Nonempty
 ·obtain⟨z₀,hz₀⟩:=b
  let d (z:K)(hz:z∈S):Hz f z (P z) (Az z):=Classical.choice (o z hz)
  have s (z:K)(hz:z∈S):(P z).natDegree<=wY:=
   (d z hz).message ▸ (d z hz).D.hPdeg
  have y (z:K)(hz:z∈S):evalContact (ubu f.F z) (P z)=0:=by
   rw[<- (d z hz).message,<- (d z hz).aed]
   unfold lY.kA.F
   exact(d z hz).D.hFvan
  have g (z:K)(hz:z∈S):A<=(Az z).card:=
   (d z hz).fitSet ▸ (d z hz).D.hAz_card
  have m (z:K)(hz:z∈S)(i:I):
    i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=c i+z^q*e i:=by
   rw[<- (d z hz).fitSet,(d z hz).fullFits,(d z hz).message,(d z hz).received]
  have a (z:K)(hz:z∈S)(i:I)(h:f.k i=3):i∈Az z:=by
   rw[<- (d z hz).fitSet]
   exact(d z hz).forcedFits i ((d z hz).orders ▸ h)
  have G:orderCount f.k 3<=99880:=by
   change (uc1.exceptions f).card+3*orderCount f.k 3<299640 at charge
   omega
  have r:=uo3 f
  have n:=u2k f.WF u f.k r (Az z₀) (g z₀ hz₀) (a z₀ hz₀) (t z₀ hz₀)
  obtain⟨Q,cert⟩:=capture x f u w C E height n
  have B (z:K)(hz:z∈S):triEval Q z (P z)=0:=
   cert.roots z (P z) (Az z) (s z hz) (y z hz)
    (fun i=>by rw[udz];exact m z hz i) (g z hz) (a z hz) (t z hz)
  have j (z:K)(hz:z∈S):
    (tG Q wY:ℤ) -
     (∑ i∈Az z,(Da Q (BinaryIRSProfile.domain i) (linePow c e q i):ℤ)) +
     2*(4649:ℤ)*((Az z).card-(A:ℤ))<=221219143:=
   arE f.WF _ u w f.k (Az z) _ cert.aBS
    (fu2 f.WF u f.k r (Az z) (g z hz) (a z hz) l) (bOH f.k r (Az z) (a z hz) _ cert.order)
  have p:adN c e q S P Az (200000000000000000*q):=
   .lineOrder Q 4649 15980 (28247882*q) 17691464237 221219143 (agV q)
    (u1f q x) cert.nonzero cert.degree cert.seed
    (bOw f.WF _ _ w G cert.aBS) B j
  exact p.card_le x s g m v
 ·rw[Finset.not_nonempty_iff_eq_empty.mp b,Finset.card_empty]
  exact Nat.zero_le _
