import ProximityPrize.SubmissionBinaryLower.ColdBase73
import ProximityPrize.SubmissionBinaryLower.ExcRows73
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ueX
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY N)
open ubi ubw ucq ucZ
open udD (G_val)
open ucK uck ucz LA Sf
open KW MX LG
open BE (jS)
open udj (regular three interpolate)
open ucg (count)
open ubx (linePow udz)
open Og (aax)
open Fa (GU Da)
open Fe.Gl (tG)
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 13000
private lemma lPt{R:Type} [Fintype R](m s b J T:ℕ)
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
open uht
namespace UG.aA3
open DC.ulB
variable {u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)
open Sc
private lemma ufr:(∑ i∈Finset.range 196,((2200:ℤ)+2*i+1))=469616:=by
 decide+kernel
private lemma uf7:
  (∑ i∈Finset.range 196,((2200:ℤ)+2*i+1)*(2*(i:ℤ)+25000+5*i+1))=12070166766:=by
 decide+kernel
private lemma aO0(n T H:ℕ)(h:H<=T):
  (Fintype.card (ud2 (Fin n) 2200 25000 T H (fun _=>196)):ℤ) -
   Fintype.card (ud7 (Fin n) 2200 25000 T H (fun _=>196) (fun _=>2)) <=
   n*(939232*((T:ℤ)+1)+12070166766*H):=by
 have b:
   (∑ i:Fin 196,(((ugH 2200 25000 T H i.val).card:ℤ)-(ugN 2200 25000 T H 2 i.val).card)) <=
    939232*((T:ℤ)+1)+12070166766*H:=by
  have c:(∑ i∈Finset.range 196,((2200:ℤ)+2*i+1)*(2*((T:ℤ)+i*H+1)+(25000+5*(i:ℤ)+1)*H)) =
    939232*((T:ℤ)+1)+12070166766*H:=by
   have a:(∑ i∈Finset.range 196,((2200:ℤ)+2*i+1)*(2*((T:ℤ)+i*H+1)+(25000+5*(i:ℤ)+1)*H)) =
     (2*((T:ℤ)+1))*(∑ i∈Finset.range 196,((2200:ℤ)+2*i+1)) +
     (H:ℤ)*(∑ i∈Finset.range 196,((2200:ℤ)+2*i+1)*(2*(i:ℤ)+25000+5*i+1)):=by
    rw[Finset.mul_sum,Finset.mul_sum,<- Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _;ring
   rw[a,ufr,uf7];ring
  rw[<- c,<- Fin.sum_univ_eq_sum_range]
  apply Finset.sum_le_sum;intro i _
  unfold ugH ugN;rw[ar8,ar8]
  have d:H<=T+i.val*H:=h.trans (Nat.le_add_right ..)
  have e:2<=25000+5*i.val:=by omega
  push_cast [Nat.cast_sub d,Nat.cast_sub e]
  have j:0<=((2200:ℤ)+2*(i:ℕ)+1)*(2*(H:ℤ)):=by positivity
  nlinarith only[j]
 have g:(Fintype.card (ud2 (Fin n) 2200 25000 T H (fun _=>196)):ℤ) =
   (n:ℤ)*(∑ i:Fin 196,((ugH 2200 25000 T H i.val).card:ℤ)):=by
  simp only[ud2,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 have f:(Fintype.card (ud7 (Fin n) 2200 25000 T H (fun _=>196) (fun _=>2)):ℤ) =
   (n:ℤ)*(∑ i:Fin 196,((ugN 2200 25000 T H 2 i.val).card:ℤ)):=by
  simp only[ud7,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 rw[g,f,<- mul_sub,<- Finset.sum_sub_distrib]
 exact mul_le_mul_of_nonneg_left b (Nat.cast_nonneg n)
private lemma u7J{x y u v W R C b paid c h g:ℕ}{f dt d a e:ℤ}
 (h1:u<=2*x)(h2:2*y<=v)(h3:2*(b:ℤ)<=f)(h4:(paid:ℤ)+a<=dt)
 (h5:2*(c:ℤ)<=d)
 (h6:(h:ℤ)-g<=e)
 (p:(v:ℤ)+2*(((W:ℤ)-R)+C+e+dt)+f+d-2*a<(u:ℤ)):
 W+C+h+(c+(b+paid))+y< x+R+g:=by omega
lemma bOs(q H e β:ℕ):
  2*(Fintype.card (Rows e (β*2200) (260000000*q+2200*H)):ℤ)<=uky q H e β:=by
 have t:=byJ e (β*2200) (260000000*q+2200*H)
 zify at t
 unfold uky
 linarith only[t]
lemma u8x(z:q=1\/q=2)(G:5242874<=f.WF)(wd:f.WF<=5625471)
  (height:mixed q f.F<=42*q)(w:5*q<=mixed q f.F)(l:∀i,f.k i<=3)
  (U:Finset I)(S:Finset K)(P:K->K[X])(t:K[X])(p:Data f U S P t)
  (u1:∀i∈U,f.k i=1)(ed:p.E.natDegree=U.card)(dd:p.D.natDegree+p.E.natDegree<=t.natDegree)
  (L B o d e β:ℕ)(bl:β<=1)(C:aUI f U S P t p β)
  (wc:392*(count f.k 0+count f.k 1+count f.k 3)<=392*293000+B+8800*t.natDegree/\B<=127000000)(E:Type) [Fintype E](s:(2:ℤ)*Fintype.card E<=amx q o d)
  (A:ugR (f.WF-5242874) (count f.k 0) (count f.k 1) (count f.k 3) L U.card t.natDegree B o d e β (uhu f).card):
  let H:=mixed q f.F
  let T:=260000000*q
  let W:=amA f U L t.natDegree B+11000*e
  let R:=↥(regular f);
    (∑ i,Fintype.card (FC (tY f U i) 2200 q T)) +
     (∑ r:R,Fintype.card (DG.acV (tY f U r.val) 2200 196 13537 (T+2200*H))) +
     Fintype.card (ud2 (Fin (uhu f).card) 2200 25000 T H (fun _=>196))+
     Fintype.card (Rows e (β*2200) (T+2200*H)⊕E⊕p.aBU 2200 13537 (T+2200*H) 7700 9761) +
     Fintype.card (Tg wY (W-wdeg wY f.F) 2199 q (T-H) 13532) <
    Fintype.card (Tg wY W 2200 q T 13537) +
     (∑ i,Fintype.card (FC (tY f U i-f.k i) 2199 q (T-H))) +
     Fintype.card (ud7 (Fin (uhu f).card) 2200 25000 T H (fun _=>196) (fun _=>2)):=by
  let H:=mixed q f.F
  let T:=260000000*q
  let W:=amA f U L t.natDegree B+11000*e
  have g:=u8B f z G U L t.natDegree B o d e β bl height w _ rfl (part f l) A
  have M:H<=T:=height.trans (Nat.mul_le_mul_right q (by decide))
  have J:392*1804152<=392*(regular f).card+392*(uhu f).card+B+8800*t.natDegree:=by have n:=part f l;change count f.k 0+count f.k 1+count f.k 3+(regular f).card+(uhu f).card=2097152 at n;omega
  have hd:1048575*13537<=W/\1048575*13532<=W-f.WF/\f.WF<=W:=by
   unfold W amA ufJ A48
   omega
  obtain⟨hsr,hcr,hWle⟩:=hd
  have wa:q*13537<=T+1:=by rcases z with rfl | rfl<;>decide
  have V:q*13532<=T-H+1:=by rcases z with rfl | rfl<;>omega
  have x (i:I):
    Ka q T H (tY f U i) (f.k i) =
     (Fintype.card (FC (tY f U i) 2200 q T):ℤ) -
      Fintype.card (FC (tY f U i-f.k i) 2199 q (T-H)):=by
   have hd:tY f U i<=9138:=by unfold tY;split_ifs<;>omega
   have O:q*(2200+2*tY f U i)<=T+1:=by rcases z with rfl | rfl<;>omega
   have Q:q*(2199+2*(tY f U i-f.k i))<=T-H+1:=by
    have:=Nat.sub_le (tY f U i) (f.k i)
    rcases z with rfl | rfl<;>omega
   have a:=TB (tY f U i) 2200 q T O
   have b:=TB (tY f U i-f.k i) 2199 q (T-H) Q
   unfold Ka
   zify [M] at a b
   linarith only[a,b]
  have y:=(uki wY W 2200 q T 13537 (by decide) hsr).1
  have v:=(uki wY (W-f.WF) 2199 q (T-H) 13532 (by decide) hcr).2
  have wb:=un8 W q T hsr wa
  have N:=un5 W f.WF q T H hWle M hcr V
  let R:= ↥(regular f)
  have m:Fintype.card R=(regular f).card:=Fintype.card_coe _
  have h (r:R):tY f U r.val=4765:=by
   have hr:=(Finset.mem_filter.mp r.property).2.1
   simp[tY,hr,r.property]
  have c:
    (∑ r:R,Fintype.card (DG.acV (tY f U r.val) 2200 196 13537 (T+2200*H))) =
     (regular f).card*(MY 4765 2200 196 13537*(T+2200*H+1)):=by
   exact lPt 4765 2200 196 13537 (T+2200*H) (by decide)
    (by decide) _ (fun r:R=>tY f U r.val) m h
  dsimp only
  rw[f.fw,c,Fintype.card_sum,Fintype.card_sum]
  have j:(aay wY (W-f.WF) 2199 q (T-H) 13532 2:ℤ) +
     2*((∑ i,Ka q T H (tY f U i) (f.k i)) +
      ((regular f).card:ℤ)*(MY 4765 2200 196 13537:ℤ)*((T:ℤ)+2200*H+1) +
      ((uhu f).card:ℤ)*(939232*((T:ℤ)+1)+12070166766*H)+agh q H (count f.k 0) U.card t.natDegree)+amx q o d+
       uky q H e β-2*ula q H U.card t.natDegree β <
     (aay wY W 2200 q T 13537 1:ℤ):=by
    rw[un7 f U u1 T H l]
    change (aay 1048575 (W-f.WF) 2199 q (T-H) 13532 2:ℤ)+_+_+_-_ <
     (aay 1048575 W 2200 q T 13537 1:ℤ)
    rw[wb,N]
    unfold uhF RF at g
    dsimp only[T,H,W,exceptional,uhu,amA] at g ⊢
    push_cast at g ⊢
    linarith only[g]
  simp only[x,Finset.sum_sub_distrib,<- Nat.cast_sum] at j
  have u:(((regular f).card*(MY 4765 2200 196 13537*(T+2200*H+1)):ℕ):ℤ) =
     ((regular f).card:ℤ)*(MY 4765 2200 196 13537:ℤ)*((T:ℤ)+2200*H+1):=by
    push_cast;ring
  rw[<-u] at j
  exact u7J y v s C (bOs q H e β) (aO0 (uhu f).card T H M) j
end UG.aA3
end ProximityPrize.SubmissionBinaryLower.ueX
namespace ProximityPrize.SubmissionBinaryLower.ueX
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY N)
open ubi ubw ucq ucZ
open udD (G_val)
open ucK uck ucz LA Sf
open KW MX LG
open BE (jS)
open udj (regular three interpolate)
open ucg (count)
open ubx (linePow udz)
open Og (aax)
open Fa (GU Da)
open Fe.Gl (tG)
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 13000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
attribute [local irreducible] rankKerD tH
open uht
namespace UG.aA3
open Sc
private lemma uex(S:Finset I):
  ∃ r:Fin S.card->I,(∀ j,r j∈S)/\(∀ i∈S,∃ j,r j=i):=by
 classical
 let e:Fin S.card ≃ ↥S:=(Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
 refine⟨fun r=>(e r).val,fun r=>(e r).property, ?_⟩
 intro i a;exact⟨e.symm ⟨i,a⟩,congrArg Subtype.val (e.apply_symm_apply ⟨i,a⟩)⟩
variable {u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)
section
lemma bAC(hq:q=1\/q=2)(wd:5242874<=f.WF)(wc:f.WF<=5625471)
  (height:mixed q f.F<=42*q)(lower:5*q<=mixed q f.F)(g:∀i,f.k i<=3)
  (U:Finset I)(S:Finset K)(P:K->K[X])(t:K[X])(p:Data f U S P t)
  (u1:∀i∈U,f.k i=1)(ed:p.E.natDegree=U.card)(dd:p.D.natDegree+p.E.natDegree<=t.natDegree)
  (L B o d e β:ℕ)(bl:β<=1)(wb:aUI f U S P t p β)
  (wy:e<=10574/\(uhu f).card<=300000)
  (wo:392*(count f.k 0+count f.k 1+count f.k 3)<=392*293000+B+8800*t.natDegree/\B<=127000000)(E:Type) [Fintype E](we:(2:ℤ)*Fintype.card E<=amx q o d)
  (C:DC.ulB.al8 f.F S (f.WF-1048574) e β)
  (wa:ugR (f.WF-5242874) (count f.k 0) (count f.k 1) (count f.k 3) L U.card t.natDegree B o d e β (uhu f).card)
  (Az:K->Finset I)(deg:∀z∈S,(P z).natDegree<=wY)(wD:∀z∈S,evalContact (ubu f.F z) (P z)=0)
  (wv:∀z∈S,A48<=(Az z).card)
  (v:∀z∈S,∀i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
  (n:∀z∈S,three f⊆Az z)
  (V:K->ℕ)(wu:∀ z∈S,6262*L+B<=6262*((Az z).filter fun i=>f.k i=0).card+V z)
  (l:∀ z∈S,∀ i,f.k i=0->i∈Az z->(alk f.F (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) 1).eval z≠0)
  (sz:7000000000<=S.card)(tl:∀z∈S,2200*G_val f.WF f.k (Az z)+0*(count f.k 0:ℤ)+8800*t.natDegree+(6262*L+B:ℕ)<=251000000)
  (tr:t.natDegree<=6755)(wq:effective f U L t.natDegree B<=24405000000)
  (wC:DC.azj E f.F BinaryIRSProfile.domain (linePow u₀ u₁ q)
   (high f) S P t 2200 22337 wY (effective f U L t.natDegree B)
   (260000000*q+2200*mixed q f.F) 15738 V):uj2 u₀ u₁ q S P Az:=by
  let H:=mixed q f.F
  let T:=260000000*q
  let W:=amA f U L t.natDegree B
  let R:=↥(regular f)
  have M:Fintype.card R=(regular f).card:=Fintype.card_coe _
  have hT:H<=T:=height.trans (Nat.mul_le_mul_right q (by decide))
  have y:=u8x f hq wd wc height lower g U S P t p u1 ed dd L B o d e β bl wb wo E we wa
  have ww:T+2200*H+H< Fintype.card K:=by
   rw[BF64.card_ext3]
   unfold T H
   omega
  have wl:T+2200*H+(13537+4*2200)*H< S.card:=by unfold T H;omega
  have A (z:K)(c:z∈S):U⊆Az z:=by
   intro i u
   apply(v z c i).mpr
   rw[<-udz]
   exact p.force i u z c
  have O:wY*(13537+4*2200)<=W+2200*(f.WF-(wY-1)):=by
   have wx:392*1804152<=392*(regular f).card+392*(uhu f).card+B+8800*t.natDegree:=by have N:=part f g;change count f.k 0+count f.k 1+count f.k 3+(regular f).card+(uhu f).card=2097152 at N;omega
   unfold W amA ufJ A48 wY
   omega
  obtain⟨ex,he,cover⟩:=uex (uhu f)
  have kh (j:Fin (uhu f).card):f.k (ex j)=2:=(Finset.mem_filter.mp (he j)).2.1
  have wp (j:Fin (uhu f).card):ueK.exceptional f (ex j):=by
   by_contra ok
   exact(Finset.mem_filter.mp (he j)).2.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,kh j,ok⟩)
  have xt (j:Fin (uhu f).card):
    ∃L:Nu K,L≠0/\Pl L 0 2 H/\
     (localized (BinaryIRSProfile.domain (ex j)) (linePow u₀ u₁ q (ex j)) f.fc).coeff 0=(Polynomial.X:Nu K)^3*L:=by
   obtain⟨L,ne,bd,eq⟩:=ukE f (show mixed q f.F<=H from le_rfl) (ex j) (wp j)
   rw[kh j] at bd eq
   exact⟨L,ne,bd,eq⟩
  choose lg hn hb hx using xt
  have wm:t.natDegree< Fintype.card K:=by rw[BF64.card_ext3];omega
  have wn:(W+11000*e)/(wY-1)<=25000:=by
   change W+2200*(f.WF-1048574)<=_ at wq
   rw[show wY=1048575 by rfl]
   omega
  obtain⟨Q,E,qn,qd,exc,zcap,wt,ord,roots⟩:=DC.lkn
   (w:=wY) (W:=W) (WF:=f.WF) (s:=2200) (q:=q) (T:=T) (H:=H) (J:=13537) (d:=7700)
   (by decide) (by decide) hT BinaryIRSProfile.domain (linePow u₀ u₁ q)
   (ubx.ugF u₀ u₁ q) f.k (tY f U) (ufg f)
   (Subtype.val:R->I) (fun _=>196) (regular f) 196
   (fun i u=>⟨⟨i,u⟩,rfl,rfl⟩)
   ex kh
   (fun i u=>by
    by_cases hr:i∈regular f
    ·exact .inl ⟨⟨i,hr⟩,rfl,by simp[ufg,hr]⟩
    have hm:i∈uhu f:=by by_contra hh;exact u (by simp[ufg,hr,hh])
    obtain⟨j,hj⟩:=cover i hm
    exact .inr ⟨j,hj,by simp[ufg,hr,hm]⟩)
   f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.fw.le f.lower f.lifted
   (urD f.F f.slope (f.degree 0) f.quartic) f.quartic f.degree f.ord f.exactOrd
   (fun r=>(Finset.mem_filter.mp r.property).2.1)
   (fun r=>(Finset.mem_filter.mp r.property).2.2) lg hx hn hb wp wn (by decide) U S P t p ww
   wm wl (by unfold H;omega) (by decide) (by decide)
   (high f) (by intro i u;have h:f.k i=2:=(Finset.mem_filter.mp u).2;simp[tY,UL,h]<;>decide) wC rfl rfl rfl O C y
  clear y O wb C wa
  have G:E.card<=2097152*(42*q):=by
   have ws:Fintype.card R<=2097152:=by
    rw[M];exact(Finset.card_le_univ _).trans (le_of_eq ahk.ahW)
   exact exc.trans (Nat.mul_le_mul ws height)
  have wg: ∀ j a,((Q.coeff j).coeff a).natDegree<=260092400*q:=by
   intro j a
   have:T+2200*H<=260092400*q:=by dsimp only[T,H];omega
   exact(zcap j a).trans this
  have wi:tG Q wY<=24500000000:=by
   change W+2200*(f.WF-1048574)<=_ at wq
   rw[show wY-1=1048574 by decide] at wt
   omega
  have wf: ∀z∈S,z∉E->BCHKSSubstitutionVanish.triEval Q z (P z)=0:=by
   intro z c he
   refine roots z he c (Az z) (deg z c) (wD z c)
    (fun i=>by rw[udz];exact v z c i) (l z c) ?_
   have wj:=un6 f U u1 g wd wc _ (Az z) (le_refl _) (wv z c) (n z c) (A z c)
   unfold W amA
   have hl:=wu z c
   unfold ufJ A48 at wj ⊢
   omega
  have wh:(W:ℤ)=9138*A48-1+392*((regular f).card:ℤ)+392*((uhu f).card:ℤ)+6262*L+
    2200*((three f).card:ℤ)+10384*U.card+8800*t.natDegree+B:=by
   unfold W amA ufJ A48
   omega
  have wr: ∀ z∈S,(tG Q wY:ℤ) -
    (∑ i∈Az z,(Da Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
    2*(4569:ℤ)*((Az z).card-(A48:ℤ))<=390000000:=by
   intro z c
   have wk (i:I)(u:i∈Az z):
     (9138:ℤ)+2200*ucU.charge (f.k i) +
      (if i∈three f then (2200:ℤ) else 0)+(if i∈U then (10384:ℤ) else 0)-(if f.k i=0 then (0:ℤ) else 0) <=
      Da Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):=by
    have o:=ord i (fun hk h=>l z c i hk u (by rw[h,eval_zero]))
    have hk:=g i
    have b (h:f.k i≠2):i ∉ regular f:=fun hr=>h (Finset.mem_filter.mp hr).2.1
    unfold DC.OZ UL tY at o
    unfold ucU.charge
    rw[min_eq_left hk]
    by_cases hj:i∈U
    ·have h:=u1 i hj
     have nr:=b (by omega)
     simp[h,hj,three,nr] at o ⊢
     omega
    interval_cases h:f.k i
    ·have nr:=b (by decide);simp[h,nr,three,hj] at o ⊢;omega
    ·have nr:=b (by decide);simp[h,nr,three,hj] at o ⊢;omega
    ·by_cases hr:i∈regular f<;>simp[h,hr,three,hj] at o ⊢<;>omega
    ·have nr:=b (by decide);simp[h,nr,three,hj] at o ⊢;omega
   have m:=Finset.sum_le_sum (fun i u=>wk i u)
   rw[Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,<- Finset.sum_filter,
    Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr (n z c),
    <- Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr (A z c),
    <- Finset.sum_filter,Finset.sum_const,Finset.sum_const,Finset.sum_const,Finset.sum_const,<- Finset.mul_sum] at m
   simp only[nsmul_eq_mul] at m
   have wz:=urQ f g (Az z)
   have wB:=tl z c
   rw[<-wz] at wB
   have wA:wY-1<=f.WF:=f.lower
   have x:=Int.ofNat_le.mpr wt
   push_cast [Nat.cast_sub wA] at x
   rw[wh,show ((wY-1:ℕ):ℤ)=1048574 by decide] at x
   push_cast at m ⊢
   have aa:((Az z).filter fun i=>f.k i=0).card<=count f.k 0:=by
    apply Finset.card_le_card
    intro i u
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp u).2⟩
   have bb:=wu z c
   omega
  exact⟨Q,E,qn,qd,G,wg,wi,wf,wr⟩
end
section
open ucb
lemma alA(W:q=1\/q=2)(O:5242874<=f.WF)(N:f.WF<=5625471)
  (height:mixed q f.F<=42*q)(v:5*q<=mixed q f.F)(h:∀i,f.k i<=3)
  (U:Finset I)(S:Finset K)(P:K->K[X])(t:K[X])(p:Data f U S P t)
  (u1:∀i∈U,f.k i=1)(ed:p.E.natDegree=U.card)(dd:p.D.natDegree+p.E.natDegree<=t.natDegree)
  (L B o d e β:ℕ)(a:Bool)(bl:β<=1)(M:aUI f U S P t p β)
  (s:e<=10574/\(uhu f).card<=300000)
  (x:392*(count f.k 0+count f.k 1+count f.k 3)<=392*293000+B+8800*t.natDegree/\B<=127000000)
  (w:DC.ulB.al8 f.F S (f.WF-1048574) e β)
  (J:ugR (f.WF-5242874) (count f.k 0) (count f.k 1) (count f.k 3) L U.card t.natDegree B o (DC.adz.ue2 a d) e β (uhu f).card)
  (Az:K->Finset I)(deg:∀z∈S,(P z).natDegree<=wY)(T:∀z∈S,evalContact (ubu f.F z) (P z)=0)
  (G:∀z∈S,A48<=(Az z).card)
  (r:∀z∈S,∀i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
  (m:∀z∈S,three f⊆Az z)
  (b:K->ℕ)(R:∀ z∈S,6262*L+B<=6262*((Az z).filter fun i=>f.k i=0).card+b z)
  (j:∀ z∈S,∀ i,f.k i=0->i∈Az z->(alk f.F (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) 1).eval z≠0)
  (sz:100000000000<=S.card)(tl:∀z∈S,2200*G_val f.WF f.k (Az z)+0*(count f.k 0:ℤ)+8800*t.natDegree+(6262*L+B:ℕ)<=251000000)
  (tr:t.natDegree<=6755)(y:effective f U L t.natDegree B<=24405000000)
  (wa:effective f U L t.natDegree B+5000*(count f.k 0+count f.k 1+count f.k 3)<=24629000000)
  (cap:effective f U L t.natDegree B+15130*(count f.k 0+count f.k 1+count f.k 3)<=25687000000)
  (mode:(o=0/\d=0/\b=0)\/(o=1/\36<=d/\d<=11650 /\
    ∃g:DC.Graph K q d,g.S=S/\∃A:K[X],A≠0/\A.natDegree<=382597 /\
     g.aZz A f.F BinaryIRSProfile.domain P t (DC.adz.ufI a) b)):
  PC u₀ u₁ q S P Az (4580000000000000000*q):=by
 apply bBT W
 have c (E:Type) [Fintype E](cheap:(2:ℤ)*Fintype.card E<=amx q o (DC.adz.ue2 a d))(mov:DC.azj E f.F BinaryIRSProfile.domain (linePow u₀ u₁ q)
   (high f) S P t 2200 22337 wY (effective f U L t.natDegree B)
   (260000000*q+2200*mixed q f.F) 15738 b):
   uj2 u₀ u₁ q S P Az:=
  bAC f W O N height v h U S P t p u1 ed dd L B o (DC.adz.ue2 a d) e β bl M s x E cheap w J
    Az deg T G r m b R j (by omega) tl tr y mov
 rcases mode with ⟨rfl,rfl,rfl⟩|⟨rfl,C,Q,g,V,A,nz,ad,pa⟩
 ·exact c Empty (by simp[amx,DC.adz.ue2]) (DC.cMt _ _ _ _ _ _ _ _ _ _ _ _ _)
 have hc:(2:ℤ)*Fintype.card (DC.rows 2200 (DC.adz.ufI a) 22337 q (DC.ecW.height (d+1)))<=amx q 1 (DC.adz.ue2 a d):=by
  simp only[amx,Nat.cast_one,mul_one]
  exact DC.ecW.u1q a q d C
 apply c _ hc
 obtain⟨l,u⟩:=floor f h
 have H:23400000000<=effective f U L t.natDegree B:=by
  have n:=part f h
  change count f.k 0+count f.k 1+count f.k 3+(regular f).card+(uhu f).card=2097152 at n
  unfold effective amA ufJ A48
  omega
 rw[<-V]
 exact DC.ecW.u7L (DC.adz.ufI a) (by cases a<;>decide) g wY _ 22337 15738 b A BinaryIRSProfile.domain (linePow u₀ u₁ q)
  (high f) (ubx.ugF _ _ _) C Q nz ad (V.symm ▸ sz)
  (by rw[BF64.card_ext3];decide) (by omega) (by omega) (by omega) u y rfl rfl rfl f.F P t f.slope.le f.invariant pa _ (by omega)
