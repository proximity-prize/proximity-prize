import ProximityPrize.SubmissionBinaryLower.BlockZ50Capture
import Mathlib.Tactic.NormNum
import Mathlib.Data.Rat.Cast.Order
set_option Elab.async false
set_option linter.all false
section UnitExteriorPlanDefs6412
namespace ProximityPrize.SubmissionBinaryLower.uoj
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open LG ubi Sf LA
open ucZ ucb ubQ
open scoped BigOperators
set_option maxRecDepth 6500
set_option maxHeartbeats 4500000
structure Profile where
 wf:ℤ
 tau:ℤ
 n0:ℤ
 n1:ℤ
 n3:ℤ
 e2:ℤ
 e1:ℤ
def Profile.afE(a:Profile):Fin 6->ℤ:=
 ![a.n0,a.n1-a.e1,a.e1,2097152-a.n0-a.n1-a.n3-a.e2,a.e2,a.n3]
noncomputable def agi {a b:BinaryIRSProfile.Index->BinaryIRSProfile.Field}{q:ℕ}{f:Model a b q}
  {z:BinaryIRSProfile.Field}{P:BinaryIRSProfile.Field[X]}{Az:Finset BinaryIRSProfile.Index}
  (d:Hz f z P Az)(tau:ℕ):Profile:=
 ⟨d.D.W_F,tau,d.D.n0,d.D.n1,d.D.n3,Ef.HV d.D,(uui d.D).card⟩
def agk(M:Fin 8->ℕ)(W T q h tau a:ℤ):ℤ:=
 (W+a)*((T+1)*M 0-q*M 1-h*M 2)-(T+1)*M 3+q*M 4+h*M 5-
  tau*((T+1)*M 2-q*M 6-h*M 7)
def umU(M:Fin 8->ℕ)(T q h:ℤ):ℤ:=
 (T+1)*M 0-q*M 1-h*M 2
end ProximityPrize.SubmissionBinaryLower.uoj
end UnitExteriorPlanDefs6412
section UnitZ45ExteriorCommon49
namespace ProximityPrize.SubmissionBinaryLower.u9Q
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY N jF)
open ubi ubw ucq ucZ Sf
open uck ucz ucK ujb LA Sc
open udD (G_val)
open lY lY.kA lY.pX
open ucb ubQ ujV uoj
open LG MX BE sY
open KW (qJ)
open udj (regular three)
open ucg (count ueQ)
open Fl (ji Ec)
open ubx (linePow udz)
open Og (aax)
open uzs
open ueX (GJ)
open BetaKernel.Table.bOl (tax exceptional avd u0L)
open Fa Fe.Gl
open scoped Classical BigOperators
set_option maxHeartbeats 3500000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority:=high) "X" => Polynomial.X
attribute [local irreducible] rankKerD tH
lemma bNd(M:Fin 8->ℕ)(q H h W T tau a k:ℤ):
  37*q*agk M W (T-k*H) q h tau a=
   (42*q-H)*agk M W (T-k*(5*q)) q 0 tau a +
   (H-5*q-h)*agk M W (T-k*(42*q)) q 0 tau a +
   h*agk M W (T-k*(42*q)) q (37*q) tau a:=by
 unfold agk
 ring
private lemma lMU{a b:I->K}{q H:ℕ}(f:Model a b q)
  (height:mixed q f.F<=H)(g:(f.F.coeff 1).coeff 2=0)(i:I)(l:i∈bcq f):
  ∃ L:Nu K,L≠0/\Pl L 0 (aOW f i) H /\
   (localized (BinaryIRSProfile.domain i) (linePow a b q i) f.fc).coeff 0=
    (X:Nu K)^(cci f i)*L:=by
 obtain⟨ord,ex⟩:=(Finset.mem_filter.mp l).2
 rcases ord with c | j
 ·obtain⟨L,n,cap,eq⟩:=ukE f height i ex
  have d:5-(2*f.k i-1)=aOW f i:=by simp[aOW,c]
  have e:2*f.k i-1=cci f i:=by simp[cci,c]
  rw[d] at cap
  rw[e] at eq
  exact⟨L,n,cap,eq⟩
 ·obtain⟨L,n,cap,eq⟩:=lNg f height g i j ex
  have d:1=aOW f i:=by unfold aOW;rw[ite_eq_right (fun h=>by omega)]
  have e:4=cci f i:=by unfold cci;rw[ite_eq_right (fun h=>by omega)]
  rw[d] at cap
  rw[e] at eq
  exact⟨L,n,cap,eq⟩
private lemma lMT{d e:I->K}{q:ℕ}(p:Do)(l:p.r=0)
  (f:Model d e q)(T H:ℕ):
  (∑ r: ↥(regular f),Fintype.card (DG.aap (primary p f r.val) p.s p.b p.J q (T+p.s*H)))=
   (∑ i: ↥(bhi f),Fintype.card (DG.aap (bcB p f i.val) p.s (abw p f i.val) p.J q (T+p.s*H))):=by
 classical
 rw[Finset.sum_coe_sort (regular f) (fun i:I=>Fintype.card (DG.aap (primary p f i) p.s p.b p.J q (T+p.s*H)))]
 rw[Finset.sum_coe_sort (bhi f) (fun i:I=>Fintype.card (DG.aap (bcB p f i) p.s (abw p f i) p.J q (T+p.s*H)))]
 have g:regular f⊆bhi f:=fun i a=>by
  obtain⟨_,hk,hreg⟩:=Finset.mem_filter.mp a
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inr hk,hreg⟩
 calc
  _= ∑ i∈regular f,Fintype.card (DG.aap (bcB p f i) p.s (abw p f i) p.J q (T+p.s*H)):=by
   apply Finset.sum_congr rfl
   intro i a
   obtain⟨_,hk,hreg⟩:=Finset.mem_filter.mp a
   simp[bcB,abw,hk,hreg]
  _=_:=by
   apply Finset.sum_subset g
   intro i a c
   obtain⟨_,qG,hreg⟩:=Finset.mem_filter.mp a
   rcases qG with h | j
   ·have k:abw p f i=0:=by simp[abw,h,hreg,l]
    rw[k];simp[DG.aap,DG.Slice]
   ·exact(c (Finset.mem_filter.mpr ⟨Finset.mem_univ _,j,hreg⟩)).elim
lemma dss{l m:I->K}{q:ℕ}
  (p:Do)(O:p.r=0)(hs:1<=p.s)(C:4<=p.J+p.s)(h c:ℕ)
  (f:Model l m q)
  (M:(f.F.coeff 1).coeff 2=0)(d:K[X][X])(x:IsReduced ((f.F.coeff 1).coeff 4) d)
  (U:mixed q f.F<=q*p.seed)(wf:wY-1<=f.WF)
  (g:K[X])(pn:g≠0)(A: ∀ i:I,g.eval (BinaryIRSProfile.domain i)≠0)
  (o: ∀ u:afD K wY (h+2*c*g.natDegree) p.s q (q*p.seed),
   (alI (ajt d) (source q (q*p.seed) u)).natDegree<=p.J ->
   u0J f.F g c p.J (q*p.seed+p.s*mixed q f.F) u=0 ->
   umZ (g^(2*c))∣resultant f.F (source q (q*p.seed) u) 1 p.s)
  (test:
   (∑ i,Fintype.card (FC (primary p f i) p.s q (q*p.seed))) +
    (∑ i: ↥(bhi f),Fintype.card (DG.aap (bcB p f i.val) p.s (abw p f i.val) p.J q (q*p.seed+p.s*mixed q f.F))) +
    Fintype.card (ud2 (↥(bcq f)) p.s (p.J+p.s) (q*p.seed) (mixed q f.F) (fun e=>abw p f e.val)) +
    Fintype.card (uwS c p.J p.s (q*p.seed+p.s*mixed q f.F) g.natDegree) +
    Fintype.card (SU wY (h+2*c*g.natDegree-f.WF) (p.s-1) q (q*p.seed-mixed q f.F) (p.J-4) d.natDegree (TS d)) <
   Fintype.card (SU wY (h+2*c*g.natDegree) p.s q (q*p.seed) p.J d.natDegree (TS d)) +
    (∑ i,Fintype.card (FC (primary p f i-f.k i) (p.s-1) q (q*p.seed-mixed q f.F))) +
    Fintype.card (ud7 (↥(bcq f)) p.s (p.J+p.s) (q*p.seed) (mixed q f.F) (fun e=>abw p f e.val) (fun e=>aOW f e.val))):
  ∃ (Q:BiPoly (Polynomial K))(E:Finset K),Q≠0/\Q.natDegree<=p.J+4*p.s /\
   E.card<=2097152*mixed q f.F /\
   (∀ j a,((Q.coeff j).coeff a).natDegree<=q*p.seed+p.s*mixed q f.F) /\
   tG Q wY+2*p.b*(regular f).card <=
    h+p.s*(f.WF-(wY-1)) /\
   (∀ i,UL (primary p f i) (f.k i) p.s <=
    Da Q (BinaryIRSProfile.domain i) (linePow l m q i)+(if i∈regular f then 2*p.b else 0)) /\
   ∀ z ∉ E,∀ (P:K[X])(fits:Finset I),P.natDegree<=wY->evalContact (ubu f.F z) P=0 ->
    (∀ i,i∈fits↔P.eval (BinaryIRSProfile.domain i)=(linePow l m q i).eval z) ->
    IsCoprime g (((ubu f.F z).coeff 1).eval P) ->
    h<(∑ i,if i∈fits then 2*primary p f i else 2*abw p f i) ->
    BCHKSSubstitutionVanish.triEval Q z P=0:=by
 classical
 let R:= ↥(regular f)
 let E:= ↥(bcq f)
 let y:R->I:=Subtype.val
 let G:E->I:=Subtype.val
 choose L Ln Lb Lf using fun e:E=>lMU f le_rfl M e.val e.property
 have v (i:I)(hi:i∈regular f): ∃ r:R,y r=i/\p.b=p.b:=⟨⟨i,hi⟩,rfl,rfl⟩
 have B (i:I)(n:abw p f i≠0):
   (∃ r:R,y r=i/\p.b=abw p f i) \/
    (∃ e:E,G e=i/\abw p f (G e)=abw p f i):=by
  rcases l3d p f i n with r | e
  ·obtain⟨_,qG,hreg⟩:=Finset.mem_filter.mp r
   rcases qG with S | N
   ·exact(n (by simp[abw,S,hreg,O])).elim
   ·have V:abw p f i=p.b:=by simp[abw,N,hreg]
    exact Or.inl ⟨⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,N,hreg⟩⟩,rfl,V.symm⟩
  ·exact Or.inr ⟨⟨i,e⟩,rfl,rfl⟩
 have t:(∑ i,Fintype.card (FC (primary p f i) p.s q (q*p.seed))) +
   (∑ r:R,Fintype.card (DG.aap (primary p f r.val) p.s p.b p.J q (q*p.seed+p.s*mixed q f.F))) +
   Fintype.card (ud2 E p.s (p.J+p.s) (q*p.seed) (mixed q f.F) (fun e=>abw p f e.val)) +
   Fintype.card (uwS c p.J p.s (q*p.seed+p.s*mixed q f.F) g.natDegree) +
   Fintype.card (SU wY (h+2*c*g.natDegree-wdeg wY f.F) (p.s-1) q (q*p.seed-mixed q f.F) (p.J-4) d.natDegree (TS d)) <
  Fintype.card (SU wY (h+2*c*g.natDegree) p.s q (q*p.seed) p.J d.natDegree (TS d)) +
   (∑ i,Fintype.card (FC (primary p f i-f.k i) (p.s-1) q (q*p.seed-mixed q f.F))) +
   Fintype.card (ud7 E p.s (p.J+p.s) (q*p.seed) (mixed q f.F) (fun e=>abw p f e.val) (fun e=>aOW f e.val)):=by
  rw[lMT p O f (q*p.seed) (mixed q f.F),f.fw]
  exact test
 have D:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d x).1
 obtain⟨Q,drop,qn,qd,Di,seed,wt,ord,capture⟩:=fyl
  (w:=wY) (W:=h+2*c*g.natDegree) (WF:=f.WF) (s:=p.s) (T:=q*p.seed)
  (H:=mixed q f.F) (J:=p.J) (JB:=p.J+p.s) (by decide) hs U (Or.inr le_rfl)
  BinaryIRSProfile.domain (linePow l m q) y G
  (regular f) p.b f.k (primary p f) (abw p f) (fun _=>p.b) (fun e=>abw p f e.val)
  (fun e=>cci f e.val) v B f.fc f.F f.eq le_rfl f.irreducible
  f.slope f.invariant f.fw.le wf f.quartic f.ord f.degree f.lifted f.exactOrd
  (ubx.ugF l m q) d x.1 x.2.1 D
  (fun r=>(Finset.mem_filter.mp r.property).2.1) (fun r=>(Finset.mem_filter.mp r.property).2.2)
  L (fun e=>aOW f e.val)
  (fun e=>(show aOW f e.val<=4 by unfold aOW;split_ifs<;>decide).trans C)
  Ln (fun e=>by unfold cci;split_ifs<;>decide) Lb Lf g pn A c h
  rfl o (fun e=>(Finset.mem_filter.mp e.property).2.2) t
 have card:Fintype.card R<=2097152:=by
  rw[Fintype.card_coe]
  exact(Finset.card_le_univ _).trans (le_of_eq ahk.ahW)
 exact⟨Q,drop,qn,qd,Di.trans (Nat.mul_le_mul_right _ card),seed,wt,ord,capture⟩
lemma ea9{J:Type} [Fintype J] [DecidableEq J](k m:J->ℕ)(Az:Finset J)
  (b extra A:ℕ)(d:(Finset.univ.filter fun i=>k i=3)⊆Az)(e:0<b*A)(a:A<=Az.card):
  2*(b*A+(∑ i,m i)+extra*(Finset.univ.filter fun i=>k i=3).card)-1 <
  ∑ i,if i∈Az then 2*(b+m i+(if k i=3 then extra else 0)) else 2*m i:=by
 have c (i:J):
   (if i∈Az then 2*(b+m i+(if k i=3 then extra else 0)) else 2*m i)=
   (if i∈Az then 2*b else 0)+2*m i +
    (if i∈(Finset.univ.filter fun i=>k i=3) then 2*extra else 0):=by
  by_cases f:i∈Az
  ·have j:(k i=3)↔i∈(Finset.univ.filter fun i=>k i=3):=by simp
   simp only[f,ite_true,j]
   split_ifs<;>ring
  ·have l:i ∉ (Finset.univ.filter fun i=>k i=3):=fun h=>f (d h)
   simp[f,l]
 simp only[c,Finset.sum_add_distrib,<- Finset.sum_filter,Finset.filter_mem_eq_inter,
  Finset.univ_inter,Finset.sum_const,nsmul_eq_mul,Nat.cast_id]
 have g:=Nat.mul_le_mul_left b a
 rw[<- Finset.mul_sum,Nat.mul_left_comm Az.card 2 b,Nat.mul_comm Az.card b,
  Nat.mul_left_comm (Finset.univ.filter fun i=>k i=3).card 2 extra,
  Nat.mul_comm (Finset.univ.filter fun i=>k i=3).card extra]
 omega
lemma ejx(p:Do)(k:1<=p.base*GJ){J:Type} [Fintype J](m:J->ℕ)(d:J->Fin 6)
  (a:Fin 6->ℕ)(e:Finset J)
  (f: ∀ i,aAS p (d i)=m i)
  (g:(∑ i,aAS p (d i))= ∑ c,(Nat.cast (a c):ℕ)*aAS p c)
  (h3:e.card=a 5):
  ((2*(p.base*GJ+(∑ i,m i) +
   (p.b+p.lI)*e.card)-1:ℕ):ℤ)=2*((p.base:ℤ)*GJ +
   (∑ c,(a c:ℤ)*aAS p c)+((p.b:ℤ)+p.lI)*a 5)-1:=by
 simp only[Nat.cast_id] at g
 have h:(∑ i,m i)= ∑ c,a c*aAS p c:=
  (Finset.sum_congr rfl (fun i _=>(f i).symm)).trans g
 have j:1<=2*(p.base*GJ+(∑ i,m i) +
   (p.b+p.lI)*e.card):=by
  exact Nat.succ_le_of_lt (Nat.mul_pos (by decide)
   (Nat.add_pos_left (Nat.add_pos_left k _) _))
 rw[Nat.cast_sub j,h,h3]
 simp only[Nat.cast_mul,Nat.cast_add,Nat.cast_sum,Nat.cast_ofNat,Nat.cast_one]
private lemma lsw{α:Type} [Fintype α](k:α->ℕ)(p:α->Prop) [DecidablePred p]:
  (Finset.univ.filter (fun i=>k i=2/\¬ p i)).card<=(Finset.univ.filter fun i=>k i=2).card:=by
 exact Finset.card_le_card (fun i a=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp a).2.1⟩)
private lemma lsB(a:Fin 6->ℕ)(n0 n1 g n3 b e d:ℕ)
  (h:n0+n1+g+n3=2097152)(j:b<=n1)(f:d<=g)
  (q:g-d=e)(k:a 0=n0)(l:a 1=n1-b)
  (m:a 2=b)(n:a 3=d)(o:a 4=e)(p:a 5=n3):
  (fun c=>(a c:ℤ))= ![(n0:ℤ),(n1:ℤ)-b,(b:ℤ),2097152-(n0:ℤ)-n1-n3-e,(e:ℤ),(n3:ℤ)]:=by
 funext c
 fin_cases c
 ·change (a 0:ℤ)=(n0:ℤ);omega
 ·change (a 1:ℤ)=(n1:ℤ)-b;omega
 ·change (a 2:ℤ)=(b:ℤ);omega
 ·change (a 3:ℤ)=2097152-(n0:ℤ)-n1-n3-e;omega
 ·change (a 4:ℤ)=(e:ℤ);omega
 ·change (a 5:ℤ)=(n3:ℤ);omega
lemma bNc{j l:I->K}{q:ℕ}{f:Model j l q}
  {z:K}{P:K[X]}{Az:Finset I}(d:Hz f z P Az)(cap: ∀ i,f.k i<=3)(tau:ℕ):
  (fun c=>(aEQ f c:ℤ))=(agi d tau).afE:=by
 obtain⟨a₀,a₁,a₂,a₃⟩:=ueQ d cap
 obtain⟨c₀,c₁,c₂,c₃,c₄,c₅⟩:=cM1 f cap
 have e:=c₁.trans (uqb.mjt f)
 have h:(uld.avd f).card=(uui d.D).card:=by
  have b:uld.avd f=
    (Finset.univ.filter fun i=>f.k i=1/\ueK.exceptional f i):=by
   simp only[uld.avd,ite_true]
  exact congrArg Finset.card (b.trans (cM9 d).1.symm)
 have g:=Ef.uss d
 have a:(regular f).card<=count f.k 2:=by
  exact lsw f.k (ueK.exceptional f)
 exact lsB (aEQ f) d.D.n0 d.D.n1 d.D.n2 d.D.n3 (uui d.D).card
  (Ef.HV d.D) (regular f).card d.D.asJ (u0L d.D)
  (a.trans (le_of_eq a₂.symm)) ((congrArg (fun n:ℕ=>n-(regular f).card) a₂).trans g)
  (c₀.trans a₀.symm) (e.trans (congrArg₂ Nat.sub a₁.symm h)) (c₂.trans h) c₃
  (c₄.trans g) (c₅.trans a₃.symm)
end ProximityPrize.SubmissionBinaryLower.u9Q
end UnitZ45ExteriorCommon49
section UnitZTilt64
namespace ProximityPrize.SubmissionBinaryLower.u9Q
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY N jF)
open ubi ubw ucq ucZ Sf
open uck ucz ucK ujb LA Sc
open udD (G_val)
open lY lY.kA lY.pX
open ucb ubQ ujV uoj
open LG MX BE sY
open KW (qJ)
open udj (regular three)
open ucg (count ueQ)
open Fl (ji Ec)
open ubx (linePow udz)
open Og (aax)
open uzs
open ueX (GJ)
open BetaKernel.Table.bOl (tax exceptional avd u0L)
open Fa Fe.Gl
open scoped Classical BigOperators
set_option maxHeartbeats 3500000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority:=high) "X" => Polynomial.X
attribute [local irreducible] rankKerD tH
lemma l0Z{o r:I->K}{q:ℕ}(p:Do)(lI:p.lI=0)
  {f:Model o r q}{z:K}{P:K[X]}{Az:Finset I}(d:Hz f z P Az)
  (cap:∀ i,f.k i<=3)(c:GJ<=Az.card)(g W:ℕ)
  (n:(p.ag3:ℤ)*g<=(p.ag3:ℤ)*G_val f.WF f.k Az)
  (m:(W:ℤ)=2*(((p.base:ℤ)+3*p.ag3)*GJ+(∑ i,(abw p f i:ℤ))+
    ((p.b:ℤ)+2*p.ag3)*(three f).card+(p.ag3:ℤ)*((g:ℤ)+1048574-f.WF))-1):
  W < ∑ i,if i∈Az then 2*primary p f i else 2*abw p f i:=by
 have l:=uld.uz9 d cap
 rw[l] at n
 let k:ℤ:=p.ag3
 let a:ℤ:=(p.base:ℤ)+3*k
 let b:ℤ:=(p.b:ℤ)+2*k
 have split (i:I):
    ((if i∈Az then 2*primary p f i else 2*abw p f i:ℕ):ℤ)=
    2*(abw p f i:ℤ)+(if i∈Az then 2*a-2*k*(2*(f.k i:ℤ)-1) else 0)+
    (if i∈three f then 2*b else 0):=by
  by_cases h:i∈Az
  · have u:i∈three f↔f.k i=3:=by simp[three]
    have w:=cap i
    simp only[u]
    unfold uoj.primary a b k
    interval_cases v:f.k i<;>norm_num[h,lI]<;>ring
  have s:i∉three f:=fun e=>h (uld.upI d e)
  simp[h,s]
 have t:((∑ i,if i∈Az then 2*primary p f i else 2*abw p f i:ℕ):ℤ)=
    2*(∑ i,(abw p f i:ℤ))+
     ((Az.card:ℤ)*(2*a)-2*k*(∑ i∈Az,(2*(f.k i:ℤ)-1)))+(three f).card*(2*b):=by
  rw[Nat.cast_sum]
  simp only[split,Finset.sum_add_distrib,<-Finset.sum_filter,Finset.filter_mem_eq_inter,
    Finset.univ_inter,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,<-Finset.mul_sum]
 have j:((GJ:ℤ)*a)<=(Az.card:ℤ)*a:=
  mul_le_mul_of_nonneg_right (by exact_mod_cast c) (by unfold a k;positivity)
 suffices h:(W:ℤ)<((∑ i,if i∈Az then 2*primary p f i else 2*abw p f i:ℕ):ℤ) by exact_mod_cast h
 rw[t,m]
 dsimp only[a,b,k] at j ⊢
 linarith only[n,j]
