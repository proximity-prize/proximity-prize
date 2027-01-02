import ProximityPrize.SubmissionBinaryLower.OuterStable72
import ProximityPrize.SubmissionBinaryLower.OuterSpots72
import ProximityPrize.SubmissionBinaryLower.GroupOfZeroMiddleHybridProfile6407
import ProximityPrize.SubmissionBinaryLower.GateShort41
set_option Elab.async false
set_option linter.all false
section ProofsOuterNative72
set_option maxHeartbeats 800000
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.uiU
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary lY
open ubi ubw ucZ ucK ucb
open scoped Classical BigOperators
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "jK" => algebraMap K L
local notation "I" => BinaryIRSProfile.Index
local notation (priority:=high) "X" => Polynomial.X
variable {u₀ u₁:I->K}{q:ℕ}{f:Model u₀ u₁ q}{z:K}{p:K[X]}{a:Finset I}
lemma i4v(d:Hz f z p a):d.D.gj 0=aq7 (cf f.F 1 0) z:=by
 have b:d.D.f1.coeff 0=d.D.gj 0:=by simpa using d.D.ukh 0
 have c:d.D.f1=(ubu f.F z).coeff 1:=by
  rw[<-d.aed]
  unfold lY.kA.f1
  rfl
 rw[<-b,c]
 simp only[aq7,cf,ubu,Polynomial.coeff_map,Polynomial.coe_mapRingHom]
lemma dz4(d:Hz f z p a){h:K[X][X]}
  (m:a5V BinaryIRSProfile.domain f.F h z)
  (n:ezo BinaryIRSProfile.domain f.F h z):
  (aC2 d.D).card<=h.natDegree:=by
 let r:=(aq7 h z).map jK
 have b:Function.Injective jK:=(algebraMap K L).injective
 have u:r≠0:=(Polynomial.map_ne_zero_iff b).mpr m.hn
 have t:r.natDegree=h.natDegree:=(natDegree_map_eq_of_injective b _).trans m.degree
 have j:aC2 d.D⊆r.roots.toFinset:=by
  intro x c
  obtain⟨e,c,hl,hb,hc⟩:=Finset.mem_filter.mp c
  have k:((d.D.gj 2).map jK).eval x=0:=((mem_roots
    (by intro z;rw[z,map_zero,eval_zero] at hl;exact hl rfl)).mp (Multiset.mem_toFinset.mp e))
  refine Multiset.mem_toFinset.mpr ((mem_roots u).mpr ?_)
  let l:K[X]→+*L:=(evalRingHom x).comp (mapRingHom jK)
  have g:l (nodes BinaryIRSProfile.domain)≠0:=by
   unfold nodes;rw[map_prod]
   apply Finset.prod_ne_zero_iff.mpr
   intro i _
   change ((X-C (BinaryIRSProfile.domain i)).map jK).eval x≠0
   rw[Polynomial.map_sub,map_X,map_C,eval_sub,eval_X,eval_C]
   exact sub_ne_zero.mpr fun s=>c ⟨i,s⟩
  have q:d.D.gj 2=aq7 (cf f.F 1 4) z:=d.cN7
  have o:d.D.gj 1=aq7 (cf f.F 1 2) z:=d.cqT
  rw[q] at k hl
  rw[o] at hb
  rw[i4v d] at hc
  apply n l g _ k hb hc
  rw[<-(shape f.slope f.invariant).1]
  unfold aq7 at hl ⊢
  rw[derivative_map,derivative_map] at hl
  exact hl
 exact(Finset.card_le_card j).trans ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans t.le))
def al8(f:Model u₀ u₁ q)(S:Finset K):Prop:=
 ∃ h:K[X][X],Gate f.F h (mixed q f.F)/\h.natDegree<=434716 /\
  ∀z∈S,a5V BinaryIRSProfile.domain f.F h z/\ezo BinaryIRSProfile.domain f.F h z
lemma ready(f:Model u₀ u₁ q)(fw:f.WF<=5677590)(a:mixed q f.F<=42*q):
 ∃ E:Finset K,E.card<=470000000*q/\∀ S:Finset K,(∀z∈S,z∉E)->al8 f S:=by
 obtain⟨h,E,g,d,ec,t⟩:=btO BinaryIRSProfile.domain BinaryIRSProfile.card_index f.irreducible.ne_zero f.slope f.invariant f.quartic
  (f.fw.le.trans fw) a
 exact⟨E,ec,fun S b=>⟨h,g,d,fun z e=>t z (b z e)⟩⟩
end ProximityPrize.SubmissionBinaryLower.uiU
end ProofsOuterNative72
section ProofsGateWr72
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.ueX
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY N)
open ubi ubw ucq ucZ
open udD (G_val)
open ucK uck ucz LA Sf
open KW MX LG
open BE (jS)
open udj (regular three interpolate uxF)
open ucg (count)
open ubx (linePow udz)
open Og (aax)
open Fa (GU Da)
open Fe.Gl (tG)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6500
private lemma hCo{R:Type} [Fintype R](m s b J T:ℕ)
  (e:2*m<=J+s)(d:b<=m)(n:ℕ)(g:R->ℕ)
  (a:Fintype.card R=n)(c: ∀j,g j=m):
  (∑j,Fintype.card (DG.acV (g j) s b J T)) =
  n*(MY m s b J*(T+1)):=by
 simp only[c,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,a,
  DG.aUG m s b J T e d]
 rfl
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
attribute [local irreducible] rankKerD tH
namespace gLQ
private lemma uow:
  oN 1048575 4023 22894 4024 =
   ![8098300,21719640600,0,22774661282324700,68722540419414782250,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private lemma uox:
  oN 1048575 4023 22894 22894 =
   ![84021745,1043535329850,0,1094224894936612335,16851151394665623364020,0,0,0]:=by
 apply Iq 1048575 4023 22894 4024 9435 0 4023 0 4024 0 0 (by decide) _ _ uow
 ·intro j a
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma uoy:
  ae3 1048575 4023 22894 =
   (84021745,1043535329850,1094224894936612335,16851151394665623364020):=by
 rw[uj1,uox];rfl
private lemma uot:
  oN 1048575 4022 22889 4023 =
   ![8094276,21703452048,0,22757686379505576,68654250385373446398,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private lemma uou:
  oN 1048575 4022 22889 22889 =
   ![83982761,1042820966682,0,1093475831694078554,16835929433782096977639,0,0,0]:=by
 apply Iq 1048575 4022 22889 4023 9433 0 4022 0 4023 0 0 (by decide) _ _ uot
 ·intro j a
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma uov:
  ae3 1048575 4022 22889 =
   (83982761,1042820966682,1093475831694078554,16835929433782096977639):=by
 rw[uj1,uou];rfl
private lemma uym:
  rankKerD 7662 4023=185068784103/\tH 7662 4023=1217503652901572:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private lemma uyn:
  rankKerD 7662 4022=185032804170/\tH 7662 4022=1217192906952331:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private lemma uyo:
  rankKerD 7661 4022=184979253633/\tH 7661 4022=1216720668769888:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private lemma uyp:
  rankKerD 7660 4022=184925711141/\tH 7660 4022=1216248553852935:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private lemma uyq:
  rankKerD 8108 4023=209759496858/\tH 8108 4023=1440704095525230:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private lemma uyr:
  rankKerD 8106 4022=209604008148/\tH 8106 4022=1439280368004323:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private lemma uyk:
  rankKerD 9435 4023=292689045474/\tH 9435 4023=2263867119515246:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private lemma uyl:
  rankKerD 9432 4022=292426464735/\tH 9432 4022=2261148486814191:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
def agV(q:ℕ):aax:=
 ⟨true,1064,11047622699,241,133,427713,10937883933,(if q=1 then 21983409480 else 38499004918),0,0⟩
lemma aqQ(q:ℕ)(a:q=1\/q=2):
  uhe.ail 7662 38985 41601381251 345978000 q (542592089*q)
   (5936200000000000000*q) (agV q)=true:=by
 rcases a with rfl | rfl<;>decide+kernel
noncomputable def ufJ {a b:I->K}{q:ℕ}(f:Model a b q):ℕ:=
 15324*GJ+892*(regular f).card+0*234963+3546*(three f).card -
  0*(f.WF-5242874)-1
noncomputable def tY {a b:I->K}{q:ℕ}(f:Model a b q)(i:I):ℕ:=
 if f.k i=0 then 7662
 else if f.k i=1 then 7662
 else if f.k i=2 then (if i∈regular f then 8108 else 7662)
 else 9435
noncomputable def ufg {a b:I->K}{q:ℕ}(f:Model a b q)(i:I):ℕ:=
 if i∈regular f then 446 else 0
def Ka(q T H m k:ℕ):ℤ:=
 (rankKerD m 4023:ℤ)*(T+1)-q*tH m 4023 -
  ((rankKerD (m-k) 4022:ℤ)*((T:ℤ)-H+1)-q*tH (m-k) 4022)
def uhE(q T H:ℕ)(n₀ n₁ n₃ a b:ℕ):ℤ:=
 (n₀:ℤ)*Ka q T H 7662 0 +
 (n₁:ℤ)*Ka q T H 7662 1 +
 (b:ℤ)*Ka q T H 7662 2 +
 (a:ℤ)*Ka q T H 8108 2 +
 (n₃:ℤ)*Ka q T H 9435 3
def RF(q:ℕ)(W WF:ℤ)(H n₀ n₁ n₃ a b:ℕ):ℤ:=
 let T:=542423123*q
 ((W+1)*(((T:ℤ)+1)*84021745-q*1043535329850) -
  (((T:ℤ)+1)*1094224894936612335-q*16851151394665623364020)) -
 ((W-WF+2)*(((T:ℤ)-H+1)*83982761-q*1042820966682) -
  (((T:ℤ)-H+1)*1093475831694078554-q*16835929433782096977639)) -
 2*(uhE q T H n₀ n₁ n₃ a b +
  (a:ℤ)*(MY 8108 4023 446 22893:ℤ)*((T:ℤ)+4023*H+1))
def ug6(q:ℕ)(b:Bool)(t n₀ n₁ n₃ a:ℤ):ℤ:=
 if q=1 then
  if b=false then
   -14562276799112753761421+45553148762798682*t+116177881946407716*n₀+58084727279937426*n₁-54663781002665536*n₃+299955001316*a
  else
   -14562266477779322783747+45553145235522720*t+116178479496555876*n₀+58085329328330694*n₁-54659696799443584*n₃+906500963912*a
 else
  if b=false then
   -29124553571382064242502+91106297441614603*t+232355763678629374*n₀+116169454452789868*n₁-109327561904552782*n₃+599910002632*a
  else
   -29124532928715202287154+91106290387062679*t+232356958778925694*n₀+116170658549576404*n₁-109319393498108878*n₃+1813001927824*a
lemma unk(q:ℕ)(f:q=1\/q=2)(a:Bool)
  (t:ℤ)(n₀ n₁ n₃ b c:ℕ)(d:n₀+n₁+n₃+b+c=2097152):
  RF q (15324*GJ-1+892*(b:ℤ)+0*(234963-t)+3546*(n₃:ℤ))
   (t+5242874) ((if a then 42 else 0)*q) n₀ n₁ n₃ b c =
  ug6 q a t n₀ n₁ n₃ c:=by
 have e:(b:ℤ)=2097152-(n₀:ℤ)-n₁-n₃-c:=by omega
 rcases f with rfl | rfl<;>cases a<;>
  norm_num[RF,ug6,uhE,Ka,MY,GJ,
   uym.1,uym.2,uyn.1,uyn.2,
   uyo.1,uyo.2,uyp.1,uyp.2,
   uyq.1,uyq.2,uyr.1,uyr.2,
   uyk.1,uyk.2,uyl.1,uyl.2,e]<;>
  ring
private lemma usC(q:ℕ)(W WF:ℤ)(H n₀ n₁ n₃ b c:ℕ)
  (k:0<q)(j:H<=42*q)
  (p0:0<RF q W WF 0 n₀ n₁ n₃ b c)
  (p1:0<RF q W WF (42*q) n₀ n₁ n₃ b c):
  0<RF q W WF H n₀ n₁ n₃ b c:=by
 have g:(42*(q:ℤ))*RF q W WF H n₀ n₁ n₃ b c =
   ((42*(q:ℤ))-H)*RF q W WF 0 n₀ n₁ n₃ b c +
   (H:ℤ)*RF q W WF (42*q) n₀ n₁ n₃ b c:=by
  unfold RF uhE Ka
  push_cast;ring
 by_contra! d
 have h:42*(q:ℤ)*RF q W WF H n₀ n₁ n₃ b c<=0:=
  mul_nonpos_of_nonneg_of_nonpos (by positivity) d
 have e:0<=(H:ℤ):=Int.natCast_nonneg H
 have f:0<=42*(q:ℤ)-H:=by omega
 rcases(show 0<(H:ℤ)\/0<42*(q:ℤ)-H by omega) with a | a
 ·have:=mul_pos a p1;have:=mul_nonneg f p0.le;omega
 ·have:=mul_pos a p0;have:=mul_nonneg e p1.le;omega
def ulO(q:ℕ)(t n₀ n₁ n₃ a:ℤ):Prop:=
 0<ug6 q false t n₀ n₁ n₃ a /\
 0<ug6 q true t n₀ n₁ n₃ a
lemma usD(q:ℕ)(e:q=1\/q=2)
  (t n₀ n₁ n₃ b:ℕ)(h3:n₃<=t)(f:n₃<=99880)(a: ¬ulO q t n₀ n₁ n₃ b):
  1000*t+1275*(2*n₀+n₁)<=319678000+1200*n₃:=by
 unfold ulO at a
 push Not at a
 by_cases d:0<ug6 q false t n₀ n₁ n₃ b
 ·have c:=a d
  rcases e with rfl | rfl<;>unfold ug6 at c<;>omega
 ·have c:ug6 q false t n₀ n₁ n₃ b<=0:=le_of_not_gt d
  rcases e with rfl | rfl<;>unfold ug6 at c<;>omega
def uj2(b c:I->K)(q:ℕ)(S:Finset K)(P:K->K[X])(Az:K->Finset I):Prop:=
 ∃ (Q:BiPoly (Polynomial K))(E:Finset K),Q≠0/\Q.natDegree<=38985 /\
  E.card<=2097152*(42*q) /\
  (∀ j a,((Q.coeff j).coeff a).natDegree<=542592089*q) /\
  tG Q wY<=41601381251 /\
  (∀ z∈S,z ∉ E->BCHKSSubstitutionVanish.triEval Q z (P z)=0) /\
  (∀ z∈S,(tG Q wY:ℤ) -
   (∑ i∈Az z,(Da Q (BinaryIRSProfile.domain i) (linePow b c q i):ℤ)) +
   2*(7662:ℤ)*((Az z).card-(GJ:ℤ))<=345978000)
private lemma un8(W q T:ℕ)(h:1048575*22893<=W)(r:q*22893<=T+1):
  (aay 1048575 W 4023 q T 22893 1:ℤ) =
   ((W:ℤ)+1)*(((T:ℤ)+1)*84021745-q*1043535329850) -
    (((T:ℤ)+1)*1094224894936612335-q*16851151394665623364020):=by
 have a:=ulF 1048575 W 4023 q T 22893 1 (by decide) (by decide) h r
 dsimp only at a;rw[uoy] at a;dsimp only at a;zify at a;linear_combination a
private lemma un5(W WF q T H:ℕ)(c:WF<=W)(b:H<=T)
  (h:1048575*22888<=W-WF)(r:q*22888<=T-H+1):
  (aay 1048575 (W-WF) 4022 q (T-H) 22888 2:ℤ) =
   ((W:ℤ)-WF+2)*(((T:ℤ)-H+1)*83982761-q*1042820966682) -
    (((T:ℤ)-H+1)*1093475831694078554-q*16835929433782096977639):=by
 have a:=ulF 1048575 (W-WF) 4022 q (T-H) 22888 2 (by decide) (by decide) h r
 dsimp only at a;rw[uov] at a;dsimp only at a;zify [c,b] at a;linear_combination a
private lemma usG
  {p:Type} [Field p] [CharP p 2]
  {o R':Type*} [Fintype o] [DecidableEq o] [Fintype R']
  {w W WF s q T H J:ℕ}(hw:1<w)(hs:1<=s)(hH:H<=T)
  (x:o ↪ p)(y:o->p[X])(hy: ∀ i,(y i).natDegree<=q)
  (k m b:o->ℕ)(d:R'->o)(N:R'→ℕ)
  (R₀:Finset o)(extra:ℕ)
  (D: ∀ i∈R₀,∃ r,d r=i/\N r=extra)
  (marks: ∀ i,b i≠0 -> ∃ r,d r=i/\N r=b i)
  (R:KerDIdx w WF 1->p[X])(F:ContactPoly (Polynomial p))
  (S:F = ∑ e,cC (R e)*ucS e.1)(height:mixed q F<=H)
  (C:Irreducible F)(h:F.natDegree=1)(U:contactDeriv F=0)
  (g:wdeg w F<=WF)(we:w-1<=WF)
  (G:Irreducible (adY F))(M:totalDegree F=5)
  (c:(F.coeff 1).natDegree=4)(B: ∀ j,(F.coeff j).natDegree<=5)
  (wa: ∀ i,twOrdGE (localized (x i) (y i) R) (k i))
  (f: ∀ i,∃ a b,a+b=k i/\acO (localized (x i) (y i) R) a b≠0)
  (V: ∀ r,k (d r)=2)(wb: ∀ r,GU (F.coeff 1) (x (d r))≠0)
  (l:(∑ i,Fintype.card (FC (m i) s q T)) +
    (∑ r,Fintype.card (DG.acV (m (d r)) s (N r) J (T+s*H))) +
    Fintype.card (Tg w (W-wdeg w F) (s-1) q (T-mixed q F) (J-5)) <
   Fintype.card (Tg w W s q T J) +
    (∑ i,Fintype.card (FC (m i-k i) (s-1) q (T-H)))):
  ∃ (Q:BiPoly (Polynomial p))(E:Finset p),Q≠0/\Q.natDegree<=J+4*s /\
   E.card<=Fintype.card R'*H/\(∀ j a,((Q.coeff j).coeff a).natDegree<=T+s*H) /\
   tG Q w+2*extra*R₀.card<=W+s*(WF-(w-1)) /\
   (∀ i,UL (m i) (k i) s<=Da Q (x i) (y i)+(if i∈R₀ then 2*extra else 0)) /\
   ∀ z ∉ E,∀ (P:p[X])(Az:Finset o),P.natDegree<=w->evalContact (ubu F z) P=0 ->
    (∀ i,i∈Az↔P.eval (x i)=(y i).eval z) ->
    W<(∑ i,if i∈Az then 2*m i else 2*b i) ->
    BCHKSSubstitutionVanish.triEval Q z P=0:=by
 let O:=W/(w-1)
 have A:Fintype.card (akd Empty s O T H Empty.elim)=0:=by
  simp only[akd,Fintype.card_sigma,Fintype.sum_empty]
 have t:Fintype.card (alu Empty s O T H Empty.elim Empty.elim)=0:=by
  simp only[alu,Fintype.card_sigma,Fintype.sum_empty]
 have wd:
   (∑ i,Fintype.card (FC (m i) s q T)) +
    (∑ r,Fintype.card (DG.acV (m (d r)) s (N r) J (T+s*H))) +
    Fintype.card (akd Empty s O T H Empty.elim) +
    Fintype.card (Tg w (W-wdeg w F) (s-1) q (T-mixed q F) (J-5)) <
   Fintype.card (Tg w W s q T J) +
    (∑ i,Fintype.card (FC (m i-k i) (s-1) q (T-H))) +
    Fintype.card (alu Empty s O T H Empty.elim Empty.elim):=by
  rw[A,t,add_zero,add_zero];exact l
 obtain⟨u,v,n,td,pr,re,_⟩:=interpolate hw hs hH (le_refl O) x y hy k m d
  (Empty.elim:Empty->o) N Empty.elim R F S height C h U G M B wa f
  Empty.elim Empty.elim Empty.elim (fun x=>x.elim) (fun x=>x.elim)
  (fun x=>x.elim) (fun x=>x.elim) wd
 have wc:=udj.uq4 F (source q T u) s J (B 0) c.le td
 exact urR hw hs x y d (Empty.elim:Empty->o)
  R₀ extra k m b N Empty.elim Empty.elim D (fun i hi=>Or.inl (marks i hi))
  R F S height C h U g we c wa V wb
  u v n wc pr re Empty.elim (fun x=>x.elim) (fun x=>x.elim)
private lemma un7{n o:I->K}{q:ℕ}
  (f:Model n o q)(T H:ℕ)(e: ∀ i,f.k i<=3):
  (∑ i:I,Ka q T H (tY f i) (f.k i)) =
   uhE q T H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card
    (Finset.univ.filter fun i:I=>f.k i=2/\i ∉ regular f).card:=by
 let j:=Finset.univ.filter fun i:I=>f.k i=0
 let l:=Finset.univ.filter fun i:I=>f.k i=1
 let b:=Finset.univ.filter fun i:I=>f.k i=2/\i ∉ regular f
 let c:=regular f
 let m:=Finset.univ.filter fun i:I=>f.k i=3
 have d: ∀ i:I,
   Ka q T H (tY f i) (f.k i) =
    (if i∈j then Ka q T H 7662 0 else 0) +
    (if i∈l then Ka q T H 7662 1 else 0) +
    (if i∈b then Ka q T H 7662 2 else 0) +
    (if i∈c then Ka q T H 8108 2 else 0) +
    (if i∈m then Ka q T H 9435 3 else 0):=by
  intro i;have p:=e i
  have a (h:f.k i≠2):i ∉ regular f:=fun hr=>h (Finset.mem_filter.mp hr).2.1
  interval_cases hki:f.k i
  ·have g:=a (by decide);simp[j,l,b,c,m,hki,g,tY]
  ·have g:=a (by decide);simp[j,l,b,c,m,hki,g,tY]
  ·by_cases hr:i∈regular f<;>simp[j,l,b,c,m,hki,hr,tY]
  ·have g:=a (by decide);simp[j,l,b,c,m,hki,g,tY]
 simp only[d,Finset.sum_add_distrib,<- Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
 rfl
private lemma urQ{d e:I->K}{q:ℕ}(f:Model d e q)
  (b: ∀ i,f.k i<=3)(Az:Finset I):
  (f.WF:ℤ)-1048574 - ∑ i∈Az,(2*(f.k i:ℤ)-1)=G_val f.WF f.k Az:=by
 have a:(∑ i∈Az,(2*(f.k i:ℤ)-1)) =
   (((Az.filter fun i=>f.k i=1).card+3*(Az.filter fun i=>f.k i=2).card +
    5*(Az.filter fun i=>3<=f.k i).card:ℕ):ℤ) -
   ((Az.filter fun i=>f.k i=0).card:ℤ):=by
  have c (i:I):(2*(f.k i:ℤ)-1)=(if f.k i=1 then (1:ℤ) else 0) +
    (if f.k i=2 then 3 else 0)+(if 3<=f.k i then 5 else 0) -
    (if f.k i=0 then 1 else 0):=by
   have g:=b i;interval_cases f.k i<;>norm_num
  simp only[c,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_ite,
   Finset.sum_const_zero,add_zero,sub_zero,Finset.sum_const,nsmul_eq_mul]
  push_cast;ring
 unfold G_val;rw[a,show ((wY-1:ℕ):ℤ)=1048574 by decide];ring
private lemma un6{n o:I->K}{q:ℕ}(f:Model n o q)
  (j: ∀ i,f.k i<=3)(s:5242874<=f.WF)(r:f.WF<=5677590)
  (Az:Finset I)(l:GJ<=Az.card)(b:three f⊆Az)
  (p:0<=G_val f.WF f.k Az):
  ufJ f < ∑ i:I,if i∈Az then 2*tY f i else 2*ufg f i:=by
 have e (i:I):
   (if i∈Az then 2*tY f i else 2*ufg f i) =
    (if i∈Az then 15324 else 0)+(if i∈regular f then 892 else 0) +
    (if i∈three f then 3546 else 0):=by
  have w:=j i
  have a (h:f.k i≠2):i ∉ regular f:=fun hr=>h (Finset.mem_filter.mp hr).2.1
  by_cases d:i∈Az
  ·interval_cases hki:f.k i
   ·have m:=a (by decide);simp[d,hki,m,three,tY]
   ·have m:=a (by decide);simp[d,hki,m,three,tY]
   ·by_cases hr:i∈regular f<;>simp[d,hki,hr,three,tY]
   ·have m:=a (by decide);simp[d,hki,m,three,tY]
  ·have v:i ∉ three f:=fun u=>d (b u)
   by_cases hr:i∈regular f<;>simp[d,hr,v,ufg]
 have g:((∑ i:I,if i∈Az then 2*tY f i else 2*ufg f i:ℕ):ℤ) =
   15324*(Az.card:ℤ)+892*((regular f).card:ℤ)+3546*((three f).card:ℤ):=by
  simp only[e,Finset.sum_add_distrib,Finset.sum_ite_mem,Finset.univ_inter,
   Finset.sum_const,smul_eq_mul];push_cast;ring
 have t:(ufJ f:ℤ) =
   15324*GJ-1+892*((regular f).card:ℤ)+3546*((three f).card:ℤ):=by
  unfold ufJ GJ;omega
 apply Int.ofNat_lt.mp;rw[g,t]
 have d:(1476421:ℤ)<=(Az.card:ℤ):=by exact_mod_cast l
 have c:(GJ:ℤ)=1476421:=rfl
 rw[c];omega
private lemma usE(wf c n₃:ℕ)(b:5242874<=wf)(a:wf<=5677590)
  (d:2097152-247000-299639<=c):
  let W:=15324*1476421+892*c+0*234963+3546*n₃-0*(wf-5242874)-1
  1048575*22893<=W/\1048575*22888<=W-wf/\wf<=W:=by
 dsimp only;omega
private lemma usF(wf e n₃ d:ℕ)(c:5242874<=wf)(b:wf<=5677590)
  (a:n₃<=99880)
  (f:d+892*e <=
   (15324*1476421+892*e+0*234963+3546*n₃-0*(wf-5242874)-1) +
    4023*(wf-1048574)):
  d<=41601381251:=by
 omega
lemma usB{g l:I->K}{q:ℕ}(hq:q=1\/q=2)
  (f:Model g l q)(M:5242874<=f.WF)(G:f.WF<=5677590)
  (height:mixed q f.F<=42*q)(m: ∀ i,f.k i<=3)
  (h3:count f.k 3<=f.WF-5242874)
  (wG:count f.k 0+count f.k 1<=247000+2*count f.k 3)
  (wc:(Finset.univ.filter fun i:I=>f.k i=2/\i ∉ regular f).card +
   3*(three f).card<=299639)
  (wa:(three f).card<=99880)
  (S:Finset K)(P:K->K[X])(Az:K->Finset I)
  (deg: ∀ z∈S,(P z).natDegree<=wY)
  (wF: ∀ z∈S,evalContact (ubu f.F z) (P z)=0)
  (wv: ∀ z∈S,GJ<=(Az z).card)
  (wb: ∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=g i+z^q*l i)
  (u: ∀ z∈S,three f⊆Az z)
  (we: ∀ z∈S,0<=G_val f.WF f.k (Az z))
  (wd: ∀ z∈S,G_val f.WF f.k (Az z)<=86000):
  uj2 g l q S P Az \/
   (1000*(f.WF-5242874)+1275*(2*count f.k 0+count f.k 1)<=319678000+1200*count f.k 3):=by
 let d:=Finset.univ.filter fun i:I=>f.k i=2/\i ∉ regular f
 have y:(three f).card=count f.k 3:=rfl
 have C:count f.k 0+count f.k 1+count f.k 3+(regular f).card+d.card=2097152:=by
  have hp: ∀ i:I,
    (if f.k i=0 then 1 else 0)+(if f.k i=1 then 1 else 0) +
    (if f.k i=3 then 1 else 0)+(if i∈regular f then 1 else 0) +
    (if f.k i=2/\i ∉ regular f then 1 else 0)=1:=by
   intro i;have hk:=m i
   have c (h:f.k i≠2):i ∉ regular f:=fun hr=>h (Finset.mem_filter.mp hr).2.1
   interval_cases hki:f.k i
   ·simp[c (by decide)]
   ·simp[c (by decide)]
   ·by_cases hr:i∈regular f<;>simp[hr]
   ·simp[c (by decide)]
  have hs:=Finset.sum_congr (s₁:=Finset.univ) rfl (fun i (_:i∈Finset.univ)=>hp i)
  simp only[Finset.sum_add_distrib,Finset.sum_ite,Finset.sum_const_zero,add_zero,
   Finset.sum_const,smul_eq_mul,mul_one,Finset.card_univ,ahk.ahW] at hs
  have wu:(Finset.univ.filter fun i:I=>i∈regular f)=regular f:=by ext i;simp
  rw[wu] at hs;exact hs
 by_cases t:ulO q (f.WF-5242874:ℕ) (count f.k 0) (count f.k 1) (count f.k 3) d.card
 ·left
  let H:=mixed q f.F
  let T:=542423123*q
  let W:=ufJ f
  have p:(W:ℤ) =
    15324*GJ-1+892*((regular f).card:ℤ) +
    0*(234963-((f.WF-5242874:ℕ):ℤ))+3546*(count f.k 3:ℤ):=by
   dsimp only[W,ufJ,GJ];rw[y];omega
  have x:((f.WF-5242874:ℕ):ℤ)+5242874=(f.WF:ℤ):=by omega
  have wy:0<RF q W f.WF 0 (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card d.card:=by
   have he:=unk q hq false (f.WF-5242874:ℕ) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card d.card C
   rw[ite_eq_right Bool.false_ne_true,<- p,zero_mul,x] at he
   exact he.symm ▸ t.1
  have wz:0<RF q W f.WF (42*q) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card d.card:=by
   have he:=unk q hq true (f.WF-5242874:ℕ) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card d.card C
   rw[ite_eq_left rfl,<- p,x] at he
   exact he.symm ▸ t.2
  have D:0<RF q W f.WF H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card d.card:=
   usC q W f.WF H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card d.card
    (by rcases hq with rfl | rfl<;>decide) height wy wz
  have hT:H<=T:=height.trans (Nat.mul_le_mul_right q (by decide))
  have wp:d.card+3*count f.k 3<=299639:=by rw[<- y];exact wc
  have O:2097152-247000-299639<=(regular f).card:=by omega
  obtain⟨hsr,hcr,hWle⟩:=usE f.WF (regular f).card (three f).card M G O
  have wD:q*22893<=T+1:=by rcases hq with rfl | rfl<;>decide
  have wC:q*22888<=T-H+1:=by rcases hq with rfl | rfl<;>omega
  have wr (i:I):
    Ka q T H (tY f i) (f.k i) =
     (Fintype.card (FC (tY f i) 4023 q T):ℤ) -
      Fintype.card (FC (tY f i-f.k i) 4022 q (T-H)):=by
   have hd:tY f i<=9435:=by unfold tY;split_ifs<;>omega
   have wA:q*(4023+2*tY f i)<=T+1:=by rcases hq with rfl | rfl<;>omega
   have wB:q*(4022+2*(tY f i-f.k i))<=T-H+1:=by
    have:=Nat.sub_le (tY f i) (f.k i)
    rcases hq with rfl | rfl<;>omega
   have a:=TB (tY f i) 4023 q T wA
   have b:=TB (tY f i-f.k i) 4022 q (T-H) wB
   unfold Ka;zify [hT] at a b;linarith only[a,b]
  have ws:=(uki wY W 4023 q T 22893 (by decide) hsr).1
  have wl:=(uki wY (W-f.WF) 4022 q (T-H) 22888 (by decide) hcr).2
  have wE:=un8 W q T hsr wD
  have wj:=un5 W f.WF q T H hWle hT hcr wC
  let R:= ↥(regular f)
  have v:Fintype.card R=(regular f).card:=Fintype.card_coe _
  have A (r:R):tY f r.val=8108:=by
   have hr:=(Finset.mem_filter.mp r.property).2.1
   simp[tY,hr,r.property]
  have n:
    (∑ r:R,Fintype.card (DG.acV (tY f r.val) 4023 446 22893 (T+4023*H))) =
     (regular f).card*(MY 8108 4023 446 22893*(T+4023*H+1)):=by
   exact hCo 8108 4023 446 22893 (T+4023*H) (by decide)
    (by decide) _ (fun r:R=>tY f r.val) v A
  have wn:
    (∑ i:I,Fintype.card (FC (tY f i) 4023 q T)) +
     (∑ r:R,Fintype.card (DG.acV (tY f r.val) 4023 446 22893 (T+4023*H))) +
     Fintype.card (Tg wY (W-wdeg wY f.F) 4022 q (T-mixed q f.F) (22893-5)) <
    Fintype.card (Tg wY W 4023 q T 22893) +
     (∑ i:I,Fintype.card (FC (tY f i-f.k i) 4022 q (T-H))):=by
   rw[n,f.fw]
   have V:
     (aay wY (W-f.WF) 4022 q (T-H) 22888 2:ℤ) +
      2*((∑ i:I,Ka q T H (tY f i) (f.k i)) +
      ((regular f).card:ℤ)*(MY 8108 4023 446 22893:ℤ)*((T:ℤ)+4023*H+1)) <
     (aay wY W 4023 q T 22893 1:ℤ):=by
    rw[un7 f T H m]
    change (aay 1048575 (W-f.WF) 4022 q (T-H) 22888 2:ℤ)+_ <
     (aay 1048575 W 4023 q T 22893 1:ℤ)
    rw[wE,wj]
    unfold RF at D
    dsimp only[T,H,W,d] at D ⊢
    linarith only[D]
   simp only[wr,Finset.sum_sub_distrib,<- Nat.cast_sum] at V
   have wi:(((regular f).card*(MY 8108 4023 446 22893*(T+4023*H+1)):ℕ):ℤ) =
     ((regular f).card:ℤ)*(MY 8108 4023 446 22893:ℤ)*((T:ℤ)+4023*H+1):=by
    push_cast;ring
   have h1:2*(Fintype.card (Tg wY (W-f.WF) 4022 q (T-H) 22888):ℤ)<=
     (aay wY (W-f.WF) 4022 q (T-H) 22888 2:ℤ):=by exact_mod_cast wl
   have h2:(aay wY W 4023 q T 22893 1:ℤ)<=
     2*(Fintype.card (Tg wY W 4023 q T 22893):ℤ):=by exact_mod_cast ws
   zify at *;linarith only[V,wi,h1,h2]
  obtain⟨Q,E,qn,qd,exc,zcap,wt,ord,roots⟩:=usG
   (w:=wY) (W:=W) (WF:=f.WF) (s:=4023) (q:=q) (T:=T) (H:=H) (J:=22893)
   (by decide) (by decide) hT BinaryIRSProfile.domain (linePow g l q)
   (ubx.ugF g l q) f.k (tY f) (ufg f)
   (Subtype.val:R->I) (fun _=>446) (regular f) 446
   (fun i hi=>⟨⟨i,hi⟩,rfl,rfl⟩)
   (fun i hi=>by
    by_cases hr:i∈regular f
    ·exact⟨⟨i,hr⟩,rfl,by simp[ufg,hr]⟩
    ·exact(hi (by simp[ufg,hr])).elim)
   f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.fw.le f.lower f.lifted
   (urD f.F f.slope (f.degree 0) f.quartic) f.quartic f.degree f.ord f.exactOrd
   (fun r=>(Finset.mem_filter.mp r.property).2.1)
   (fun r=>(Finset.mem_filter.mp r.property).2.2) wn
  have N:E.card<=2097152*(42*q):=by
   have wq:Fintype.card R<=2097152:=by
    rw[v];exact(Finset.card_le_univ _).trans (le_of_eq ahk.ahW)
   exact exc.trans (Nat.mul_le_mul wq height)
  have wg: ∀ j a,((Q.coeff j).coeff a).natDegree<=542592089*q:=by
   intro j a
   have:T+4023*H<=542592089*q:=by dsimp only[T,H];omega
   exact(zcap j a).trans this
  have wh:tG Q wY<=41601381251:=by
   have h1:tG Q wY+892*(regular f).card <=
     W+4023*(f.WF-1048574):=by simpa only[show wY-1=1048574 by decide] using wt
   exact usF f.WF (regular f).card (three f).card (tG Q wY) M G wa h1
  have wf: ∀ z∈S,z ∉ E->BCHKSSubstitutionVanish.triEval Q z (P z)=0:=by
   intro z U he
   exact roots z he (P z) (Az z) (deg z U) (wF z U)
    (fun i=>by rw[udz];exact wb z U i)
    (un6 f m M G (Az z) (wv z U) (u z U) (we z U))
  have wo: ∀ z∈S,(tG Q wY:ℤ) -
    (∑ i∈Az z,(Da Q (BinaryIRSProfile.domain i) (linePow g l q i):ℤ)) +
    2*(7662:ℤ)*((Az z).card-(GJ:ℤ))<=345978000:=by
   intro z U
   have wm (i:I):
     (15324:ℤ)+4023*ucU.charge (f.k i) +
      (if i∈three f then (3546:ℤ) else 0) <=
      Da Q (BinaryIRSProfile.domain i) (linePow g l q i):=by
    have o:=ord i;have hk:=m i
    have c (h:f.k i≠2):i ∉ regular f:=fun hr=>h (Finset.mem_filter.mp hr).2.1
    unfold UL tY at o;unfold ucU.charge
    rw[min_eq_left hk]
    interval_cases h:f.k i
    ·have nr:=c (by decide);simp[h,nr,three] at o ⊢;omega
    ·have nr:=c (by decide);simp[h,nr,three] at o ⊢;omega
    ·by_cases hr:i∈regular f<;>simp[h,hr,three] at o ⊢<;>omega
    ·have nr:=c (by decide);simp[h,nr,three] at o ⊢;omega
   have e:=Finset.sum_le_sum (fun i (_:i∈Az z)=>wm i)
   rw[Finset.sum_add_distrib,Finset.sum_add_distrib,<- Finset.sum_filter,
    Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr (u z U),
    Finset.sum_const,Finset.sum_const,<- Finset.mul_sum] at e
   simp only[nsmul_eq_mul] at e
   have ww:=urQ f m (Az z)
   have wk:=wd z U
   rw[<- ww] at wk
   have wx:wY-1<=f.WF:=f.lower
   have B:(tG Q wY:ℤ)+892*((regular f).card:ℤ) <=
     (15324*GJ-1+892*((regular f).card:ℤ) +
      0*(234963-((f.WF-5242874:ℕ):ℤ))+3546*((three f).card:ℤ)) +
     4023*((f.WF:ℤ)-1048574):=by
    have:=Int.ofNat_le.mpr wt
    push_cast [Nat.cast_sub wx] at this
    rw[p,<- y,show ((wY-1:ℕ):ℤ)=1048574 by decide] at this
    linarith only[this]
   have wj:(∑ i∈Az z,ucU.charge (f.k i)) = ∑ i∈Az z,(2*(f.k i:ℤ)-1):=
    Finset.sum_congr rfl fun i _=>by unfold ucU.charge;rw[min_eq_left (m i)]
   rw[wj] at e
   push_cast at e wk ⊢
   change _<=(345978000:ℤ)
   dsimp only[GJ] at B ⊢
   linarith only[B,e,wk]
  exact⟨Q,E,qn,qd.trans (by decide),N,wg,wh,wf,wo⟩
 ·right
  exact usD q hq (f.WF-5242874) (count f.k 0) (count f.k 1) (count f.k 3) d.card h3 wa t
