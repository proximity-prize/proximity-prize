import ProximityPrize.SubmissionBinaryLower.ThinTotal69
import ProximityPrize.SubmissionBinaryLower.HotBase73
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
private lemma lPs{R:Type} [Fintype R](m s b J T:ℕ)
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
namespace uiv.aA3
open DC.dgI
variable {u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)
open Sc
private lemma ufr:(∑ i∈Finset.range 354,((1860:ℤ)+2*i+1))=783756:=by
 decide+kernel
private lemma uf7:
  (∑ i∈Finset.range 354,((1860:ℤ)+2*i+1)*(2*(i:ℤ)+25000+5*i+1))=20614769389:=by
 decide+kernel
private lemma aO0(n T H:ℕ)(h:H<=T):
  (Fintype.card (ud2 (Fin n) 1860 25000 T H (fun _=>354)):ℤ) -
   Fintype.card (ud7 (Fin n) 1860 25000 T H (fun _=>354) (fun _=>2)) <=
   n*(1567512*((T:ℤ)+1)+20614769389*H):=by
 have b:
   (∑ i:Fin 354,(((ugH 1860 25000 T H i.val).card:ℤ)-(ugN 1860 25000 T H 2 i.val).card)) <=
    1567512*((T:ℤ)+1)+20614769389*H:=by
  have c:(∑ i∈Finset.range 354,((1860:ℤ)+2*i+1)*(2*((T:ℤ)+i*H+1)+(25000+5*(i:ℤ)+1)*H)) =
    1567512*((T:ℤ)+1)+20614769389*H:=by
   have a:(∑ i∈Finset.range 354,((1860:ℤ)+2*i+1)*(2*((T:ℤ)+i*H+1)+(25000+5*(i:ℤ)+1)*H)) =
     (2*((T:ℤ)+1))*(∑ i∈Finset.range 354,((1860:ℤ)+2*i+1)) +
     (H:ℤ)*(∑ i∈Finset.range 354,((1860:ℤ)+2*i+1)*(2*(i:ℤ)+25000+5*i+1)):=by
    rw[Finset.mul_sum,Finset.mul_sum,<- Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _;ring
   rw[a,ufr,uf7];ring
  rw[<- c,<- Fin.sum_univ_eq_sum_range]
  apply Finset.sum_le_sum;intro i _
  unfold ugH ugN;rw[ar8,ar8]
  have d:H<=T+i.val*H:=h.trans (Nat.le_add_right ..)
  have e:2<=25000+5*i.val:=by omega
  push_cast [Nat.cast_sub d,Nat.cast_sub e]
  have j:0<=((1860:ℤ)+2*(i:ℕ)+1)*(2*(H:ℤ)):=by positivity
  nlinarith only[j]
 have g:(Fintype.card (ud2 (Fin n) 1860 25000 T H (fun _=>354)):ℤ) =
   (n:ℤ)*(∑ i:Fin 354,((ugH 1860 25000 T H i.val).card:ℤ)):=by
  simp only[ud2,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 have f:(Fintype.card (ud7 (Fin n) 1860 25000 T H (fun _=>354) (fun _=>2)):ℤ) =
   (n:ℤ)*(∑ i:Fin 354,((ugN 1860 25000 T H 2 i.val).card:ℤ)):=by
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
  2*(Fintype.card (Rows e (β*1860) (260000000*q+1860*H)):ℤ)<=uky q H e β:=by
 have t:=byJ e (β*1860) (260000000*q+1860*H)
 zify at t
 unfold uky
 linarith only[t]
lemma u8x(z:q=1\/q=2)(G:5242874<=f.WF)(wd:f.WF<=5625471)
  (height:mixed q f.F<=42*q)(w:5*q<=mixed q f.F)(l:∀i,f.k i<=3)
  (U:Finset I)(S:Finset K)(P:K->K[X])(t:K[X])(p:Data f U S P t)
  (u1:∀i∈U,f.k i=1)(ed:p.E.natDegree=U.card)(dd:p.D.natDegree+p.E.natDegree<=t.natDegree)
  (L B o d e β:ℕ)(bl:β<=1)(C:aUI f U S P t p β)
  (wc:count f.k 0+count f.k 1+count f.k 3<=122083/\B<=120000000)(E:Type) [Fintype E](s:(2:ℤ)*Fintype.card E<=amx q o d)
  (A:ugR (f.WF-5242874) (count f.k 0) (count f.k 1) (count f.k 3) L U.card t.natDegree B o d e β (uhu f).card):
  let H:=mixed q f.F
  let T:=260000000*q
  let W:=amA f U L t.natDegree B+9300*e
  let R:=↥(regular f);
    (∑ i,Fintype.card (FC (tY f U i) 1860 q T)) +
     (∑ r:R,Fintype.card (DG.acV (tY f U r.val) 1860 354 12149 (T+1860*H))) +
     Fintype.card (ud2 (Fin (uhu f).card) 1860 25000 T H (fun _=>354))+
     Fintype.card (Rows e (β*1860) (T+1860*H)⊕E⊕p.aBU 1860 12149 (T+1860*H) 6862 9761) +
     Fintype.card (Tg wY (W-wdeg wY f.F) 1859 q (T-H) 12144) <
    Fintype.card (Tg wY W 1860 q T 12149) +
     (∑ i,Fintype.card (FC (tY f U i-f.k i) 1859 q (T-H))) +
     Fintype.card (ud7 (Fin (uhu f).card) 1860 25000 T H (fun _=>354) (fun _=>2)):=by
  let H:=mixed q f.F
  let T:=260000000*q
  let W:=amA f U L t.natDegree B+9300*e
  have g:=u8B f z G U L t.natDegree B o d e β bl height w _ rfl (part f l) A
  have M:H<=T:=height.trans (Nat.mul_le_mul_right q (by decide))
  have J:708*1804152<=708*(regular f).card+708*(uhu f).card+B+7440*t.natDegree:=by have n:=part f l;change count f.k 0+count f.k 1+count f.k 3+(regular f).card+(uhu f).card=2097152 at n;omega
  have hd:1048575*12149<=W/\1048575*12144<=W-f.WF/\f.WF<=W:=by
   unfold W amA ufJ A48
   omega
  obtain⟨hsr,hcr,hWle⟩:=hd
  have wa:q*12149<=T+1:=by rcases z with rfl | rfl<;>decide
  have V:q*12144<=T-H+1:=by rcases z with rfl | rfl<;>omega
  have x (i:I):
    Ka q T H (tY f U i) (f.k i) =
     (Fintype.card (FC (tY f U i) 1860 q T):ℤ) -
      Fintype.card (FC (tY f U i-f.k i) 1859 q (T-H)):=by
   have hd:tY f U i<=8144:=by unfold tY;split_ifs<;>omega
   have O:q*(1860+2*tY f U i)<=T+1:=by rcases z with rfl | rfl<;>omega
   have Q:q*(1859+2*(tY f U i-f.k i))<=T-H+1:=by
    have:=Nat.sub_le (tY f U i) (f.k i)
    rcases z with rfl | rfl<;>omega
   have a:=TB (tY f U i) 1860 q T O
   have b:=TB (tY f U i-f.k i) 1859 q (T-H) Q
   unfold Ka
   zify [M] at a b
   linarith only[a,b]
  have y:=(uki wY W 1860 q T 12149 (by decide) hsr).1
  have v:=(uki wY (W-f.WF) 1859 q (T-H) 12144 (by decide) hcr).2
  have wb:=un8 W q T hsr wa
  have N:=un5 W f.WF q T H hWle M hcr V
  let R:= ↥(regular f)
  have m:Fintype.card R=(regular f).card:=Fintype.card_coe _
  have h (r:R):tY f U r.val=4426:=by
   have hr:=(Finset.mem_filter.mp r.property).2.1
   simp[tY,hr,r.property]
  have c:
    (∑ r:R,Fintype.card (DG.acV (tY f U r.val) 1860 354 12149 (T+1860*H))) =
     (regular f).card*(MY 4426 1860 354 12149*(T+1860*H+1)):=by
   exact lPs 4426 1860 354 12149 (T+1860*H) (by decide)
    (by decide) _ (fun r:R=>tY f U r.val) m h
  dsimp only
  rw[f.fw,c,Fintype.card_sum,Fintype.card_sum]
  have j:(aay wY (W-f.WF) 1859 q (T-H) 12144 2:ℤ) +
     2*((∑ i,Ka q T H (tY f U i) (f.k i)) +
      ((regular f).card:ℤ)*(MY 4426 1860 354 12149:ℤ)*((T:ℤ)+1860*H+1) +
      ((uhu f).card:ℤ)*(1567512*((T:ℤ)+1)+20614769389*H)+agh q H (count f.k 0) U.card t.natDegree)+amx q o d+
       uky q H e β-2*ula q H U.card t.natDegree β <
     (aay wY W 1860 q T 12149 1:ℤ):=by
    rw[un7 f U u1 T H l]
    change (aay 1048575 (W-f.WF) 1859 q (T-H) 12144 2:ℤ)+_+_+_-_ <
     (aay 1048575 W 1860 q T 12149 1:ℤ)
    rw[wb,N]
    unfold uhF RF at g
    dsimp only[T,H,W,exceptional,uhu,amA] at g ⊢
    push_cast at g ⊢
    linarith only[g]
  simp only[x,Finset.sum_sub_distrib,<- Nat.cast_sum] at j
  have u:(((regular f).card*(MY 4426 1860 354 12149*(T+1860*H+1)):ℕ):ℤ) =
     ((regular f).card:ℤ)*(MY 4426 1860 354 12149:ℤ)*((T:ℤ)+1860*H+1):=by
    push_cast;ring
  rw[<-u] at j
  exact u7J y v s C (bOs q H e β) (aO0 (uhu f).card T H M) j
end uiv.aA3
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
namespace uiv.aA3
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
  (we:e<=11677/\(uhu f).card<=299639)
  (wp:count f.k 0+count f.k 1+count f.k 3<=122083/\B<=120000000)(E:Type) [Fintype E](wf:(2:ℤ)*Fintype.card E<=amx q o d)
  (C:DC.ulB.al8 f.F S (f.WF-1048574) e β)
  (wa:ugR (f.WF-5242874) (count f.k 0) (count f.k 1) (count f.k 3) L U.card t.natDegree B o d e β (uhu f).card)
  (Az:K->Finset I)(deg:∀z∈S,(P z).natDegree<=wY)(wD:∀z∈S,evalContact (ubu f.F z) (P z)=0)
  (ww:∀z∈S,A48<=(Az z).card)
  (v:∀z∈S,∀i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
  (n:∀z∈S,three f⊆Az z)
  (V:K->ℕ)(wv:∀ z∈S,5580*L+B<=5580*((Az z).filter fun i=>f.k i=0).card+V z)
  (l:∀ z∈S,∀ i,f.k i=0->i∈Az z->(alk f.F (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) 1).eval z≠0)
  (sz:7000000000<=S.card)(tl:∀z∈S,1860*G_val f.WF f.k (Az z)+0*(count f.k 0:ℤ)+7440*t.natDegree+(5580*L+B:ℕ)<=237000000)
  (tr:t.natDegree<=6755)(wr:effective f U L t.natDegree B<=22500000000)
  (wC:DC.azj E f.F BinaryIRSProfile.domain (linePow u₀ u₁ q)
   (high f) S P t 1860 19589 wY (effective f U L t.natDegree B)
   (260000000*q+1860*mixed q f.F) 14432 V):uj2 u₀ u₁ q S P Az:=by
  let H:=mixed q f.F
  let T:=260000000*q
  let W:=amA f U L t.natDegree B
  let R:=↥(regular f)
  have M:Fintype.card R=(regular f).card:=Fintype.card_coe _
  have hT:H<=T:=height.trans (Nat.mul_le_mul_right q (by decide))
  have y:=u8x f hq wd wc height lower g U S P t p u1 ed dd L B o d e β bl wb wp E wf wa
  have wx:T+1860*H+H< Fintype.card K:=by
   rw[BF64.card_ext3]
   unfold T H
   omega
  have wm:T+1860*H+(12149+4*1860)*H< S.card:=by unfold T H;omega
  have A (z:K)(c:z∈S):U⊆Az z:=by
   intro i u
   apply(v z c i).mpr
   rw[<-udz]
   exact p.force i u z c
  have O:wY*(12149+4*1860)<=W+1860*(f.WF-(wY-1)):=by
   have wy:708*1804152<=708*(regular f).card+708*(uhu f).card+B+7440*t.natDegree:=by have N:=part f g;change count f.k 0+count f.k 1+count f.k 3+(regular f).card+(uhu f).card=2097152 at N;omega
   unfold W amA ufJ A48 wY
   omega
  obtain⟨ex,he,cover⟩:=uex (uhu f)
  have kh (j:Fin (uhu f).card):f.k (ex j)=2:=(Finset.mem_filter.mp (he j)).2.1
  have wq (j:Fin (uhu f).card):ueK.exceptional f (ex j):=by
   by_contra ok
   exact(Finset.mem_filter.mp (he j)).2.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,kh j,ok⟩)
  have xt (j:Fin (uhu f).card):
    ∃L:Nu K,L≠0/\Pl L 0 2 H/\
     (localized (BinaryIRSProfile.domain (ex j)) (linePow u₀ u₁ q (ex j)) f.fc).coeff 0=(Polynomial.X:Nu K)^3*L:=by
   obtain⟨L,ne,bd,eq⟩:=ukE f (show mixed q f.F<=H from le_rfl) (ex j) (wq j)
   rw[kh j] at bd eq
   exact⟨L,ne,bd,eq⟩
  choose lg hn hb hx using xt
  have wn:t.natDegree< Fintype.card K:=by rw[BF64.card_ext3];omega
  have wo:(W+9300*e)/(wY-1)<=25000:=by
   change W+1860*(f.WF-1048574)<=_ at wr
   rw[show wY=1048575 by rfl]
   omega
  obtain⟨Q,E,qn,qd,exc,zcap,wt,ord,roots⟩:=DC.lkp
   (w:=wY) (W:=W) (WF:=f.WF) (s:=1860) (q:=q) (T:=T) (H:=H) (J:=12149) (d:=6862)
   (by decide) (by decide) hT BinaryIRSProfile.domain (linePow u₀ u₁ q)
   (ubx.ugF u₀ u₁ q) f.k (tY f U) (ufg f)
   (Subtype.val:R->I) (fun _=>354) (regular f) 354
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
   (fun r=>(Finset.mem_filter.mp r.property).2.2) lg hx hn hb wq wo (by decide) U S P t p wx
   wn wm (by unfold H;omega) (by decide) (by decide)
   (high f) (by intro i u;have h:f.k i=2:=(Finset.mem_filter.mp u).2;simp[tY,UL,h]<;>decide) wC rfl rfl rfl O C y
  clear y O wb C wa
  have G:E.card<=2097152*(42*q):=by
   have wu:Fintype.card R<=2097152:=by
    rw[M];exact(Finset.card_le_univ _).trans (le_of_eq ahk.ahW)
   exact exc.trans (Nat.mul_le_mul wu height)
  have wh: ∀ j a,((Q.coeff j).coeff a).natDegree<=260092400*q:=by
   intro j a
   have:T+1860*H<=260092400*q:=by dsimp only[T,H];omega
   exact(zcap j a).trans this
  have wj:tG Q wY<=24500000000:=by
   change W+1860*(f.WF-1048574)<=_ at wr
   rw[show wY-1=1048574 by decide] at wt
   omega
  have wg: ∀z∈S,z∉E->BCHKSSubstitutionVanish.triEval Q z (P z)=0:=by
   intro z c he
   refine roots z he c (Az z) (deg z c) (wD z c)
    (fun i=>by rw[udz];exact v z c i) (l z c) ?_
   have wk:=un6 f U u1 g wd wc _ (Az z) (le_refl _) (ww z c) (n z c) (A z c)
   unfold W amA
   have hl:=wv z c
   unfold ufJ A48 at wk ⊢
   omega
  have wi:(W:ℤ)=8144*A48-1+708*((regular f).card:ℤ)+708*((uhu f).card:ℤ)+5580*L+
    1400*((three f).card:ℤ)+11378*U.card+7440*t.natDegree+B:=by
   unfold W amA ufJ A48
   omega
  have ws: ∀ z∈S,(tG Q wY:ℤ) -
    (∑ i∈Az z,(Da Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
    2*(4072:ℤ)*((Az z).card-(A48:ℤ))<=450000000:=by
   intro z c
   have wl (i:I)(u:i∈Az z):
     (8144:ℤ)+1860*ucU.charge (f.k i) +
      (if i∈three f then (1400:ℤ) else 0)+(if i∈U then (11378:ℤ) else 0)-(if f.k i=0 then (0:ℤ) else 0) <=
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
   have m:=Finset.sum_le_sum (fun i u=>wl i u)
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
   rw[wi,show ((wY-1:ℕ):ℤ)=1048574 by decide] at x
   push_cast at m ⊢
   have aa:((Az z).filter fun i=>f.k i=0).card<=count f.k 0:=by
    apply Finset.card_le_card
    intro i u
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp u).2⟩
   have bb:=wv z c
   have wE:=we.2
   omega
  exact⟨Q,E,qn,qd,G,wh,wj,wg,ws⟩
end
section
open ucb
private lemma iBk(s a b J q:ℕ)(n:ℕ->ℕ)(h:a<=b):
  Fintype.card (DC.rows s a J q n)<=Fintype.card (DC.rows s b J q n):=by
 unfold DC.rows
 rw[Fintype.card_sigma,Fintype.card_sigma]
 apply Finset.sum_le_sum
 intro i _
 simp only[Fintype.card_prod,Fintype.card_fin]
 apply Nat.mul_le_mul_right
 unfold DC.free
 omega
private lemma izq(a:Bool)(q d:ℕ)(c:36<=d):
  (2:ℤ)*Fintype.card (DC.rows 1860 (DC.ufN.ufI a) 19589 q (DC.b9X.height (d+1)))<=
  q*(429182588501054740+32958895297218000*(DC.ufN.ue2 a d:ℤ)):=by
 have b:DC.ufN.ufI a<=DC.b9X.ufI false:=by cases a<;>decide
 have e:DC.b9X.ue2 false d=DC.ufN.ue2 a d:=by
  unfold DC.b9X.ue2 DC.ufN.ue2
  split_ifs<;>omega
 have h:=DC.b9X.u1q false q d c
 rw[e] at h
 refine le_trans ?_ h
 exact mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr (iBk _ _ _ _ _ _ b)) (by decide)
lemma alA(V:q=1\/q=2)(N:5242874<=f.WF)(M:f.WF<=5625471)
  (height:mixed q f.F<=42*q)(v:5*q<=mixed q f.F)(h:∀i,f.k i<=3)
  (U:Finset I)(S:Finset K)(P:K->K[X])(t:K[X])(p:Data f U S P t)
  (u1:∀i∈U,f.k i=1)(ed:p.E.natDegree=U.card)(dd:p.D.natDegree+p.E.natDegree<=t.natDegree)
  (L B o d e β:ℕ)(a:Bool)(bl:β<=1)(J:aUI f U S P t p β)
  (s:e<=11677/\(uhu f).card<=299639)
  (x:count f.k 0+count f.k 1+count f.k 3<=122083/\B<=120000000)
  (w:DC.ulB.al8 f.F S (f.WF-1048574) e β)
  (G:ugR (f.WF-5242874) (count f.k 0) (count f.k 1) (count f.k 3) L U.card t.natDegree B o (DC.ufN.ue2 a d) e β (uhu f).card)
  (Az:K->Finset I)(deg:∀z∈S,(P z).natDegree<=wY)(R:∀z∈S,evalContact (ubu f.F z) (P z)=0)
  (C:∀z∈S,A48<=(Az z).card)
  (r:∀z∈S,∀i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
  (m:∀z∈S,three f⊆Az z)
  (b:K->ℕ)(Q:∀ z∈S,5580*L+B<=5580*((Az z).filter fun i=>f.k i=0).card+b z)
  (j:∀ z∈S,∀ i,f.k i=0->i∈Az z->(alk f.F (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) 1).eval z≠0)
  (sz:100000000000<=S.card)(tl:∀z∈S,1860*G_val f.WF f.k (Az z)+0*(count f.k 0:ℤ)+7440*t.natDegree+(5580*L+B:ℕ)<=237000000)
  (tr:t.natDegree<=6755)(wa:effective f U L t.natDegree B<=22450000000)
  (mode:(o=0/\d=0/\b=0)\/(o=1/\36<=d/\d<=11650 /\
    ∃g:DC.Graph K q d,g.S=S/\∃A:K[X],A≠0/\A.natDegree<=382597 /\
     g.aZz A f.F BinaryIRSProfile.domain P t (DC.ufN.ufI a) b)):
  PC u₀ u₁ q S P Az (4580000000000000000*q):=by
 apply bBT V
 have c (E:Type) [Fintype E](cheap:(2:ℤ)*Fintype.card E<=amx q o (DC.ufN.ue2 a d))(mov:DC.azj E f.F BinaryIRSProfile.domain (linePow u₀ u₁ q)
   (high f) S P t 1860 19589 wY (effective f U L t.natDegree B)
   (260000000*q+1860*mixed q f.F) 14432 b):
   uj2 u₀ u₁ q S P Az:=
  bAC f V N M height v h U S P t p u1 ed dd L B o (DC.ufN.ue2 a d) e β bl J s x E cheap w G
    Az deg R C r m b Q j (by omega) tl tr (by omega) mov
 rcases mode with ⟨rfl,rfl,rfl⟩|⟨rfl,y,O,g,T,A,nz,W,pa⟩
 ·exact c Empty (by simp[amx,DC.ufN.ue2]) (DC.cMt _ _ _ _ _ _ _ _ _ _ _ _ _)
 have hc:(2:ℤ)*Fintype.card (DC.rows 1860 (DC.ufN.ufI a) 19589 q (DC.b9X.height (d+1)))<=amx q 1 (DC.ufN.ue2 a d):=by
  simp only[amx,Nat.cast_one,mul_one]
  exact izq a q d y
 apply c _ hc
 obtain⟨l,u⟩:=floor f h
 have H:20500000000<=effective f U L t.natDegree B:=by
  have n:=part f h
  change count f.k 0+count f.k 1+count f.k 3+(regular f).card+(uhu f).card=2097152 at n
  unfold effective amA ufJ A48
  omega
 rw[<-T]
 exact DC.b9X.u7L (DC.ufN.ufI a) (by cases a<;>decide) g wY _ 19589 14432 b A BinaryIRSProfile.domain (linePow u₀ u₁ q)
  (high f) (ubx.ugF _ _ _) y O nz W (T.symm ▸ sz)
  (by rw[BF64.card_ext3];decide) (by omega) u (by omega) rfl rfl rfl f.F P t f.slope.le f.invariant pa _ (by omega)
end
end uiv.aA3
end ProximityPrize.SubmissionBinaryLower.ueX
section ProofsThinGraded69
namespace ProximityPrize.SubmissionBinaryLower.MX
open Polynomial ubi ubw ucq
section
open uck uf8 ucK ucz
open uoH Sc
open LA hiding Aux
open ug8 ukL umH urJ
open Fa uf4 LG BE sY
open KW (bGG)
open scoped Classical BigOperators
set_option maxHeartbeats 3500000
set_option maxRecDepth 5500
variable {K:Type} [Field K] [CharP K 2]{I R B:Type*} [Fintype I] [Fintype R] [Fintype B]
lemma ioL{A:Type} [Fintype A]{w W WF s q T H J JB:ℕ}
  (hw:1< w)(hs:1<=s)(hH:H<=T)(wr:W/(w-1)<=JB\/J+s<=JB)
  (x:I->K)(y:I->K[X])(hy:∀ i,(y i).natDegree<=q)
  (n f:I->ℕ)(O:R->I)(G:B->I)(m k:R->ℕ)(c:B->ℕ)
  (fc:KerDIdx w WF 1->K[X])(F:ContactPoly (Polynomial K))
  (wn:F=∑ e,cC (fc e)*ucS e.1)(height:mixed q F<=H)
  (we:Irreducible F)(P:F.natDegree=1)(wp:contactDeriv F=0)
  (wg:Irreducible (adY F))
  (d:K[X][X])(dn:d≠0)(dp:(line d d.derivative).IsPrimitive)
  (cap:(alI (ajt d) F).natDegree=4)
  (wl:∀ j,(F.coeff j).natDegree<=5)
  (ws:∀ i,twOrdGE (localized (x i) (y i) fc) (n i))
  (wa:∀ i,∃ a b,a+b=n i/\acO (localized (x i) (y i) fc) a b≠0)
  (a L:B->Nu K)(db:B->ℕ)
  (hd:∀ i,db i<=JB)(wm:∀ i,L i≠0)
  (ha:∀ i,Pl (a i) 0 5 0)(hL:∀ i,Pl (L i) 0 (db i) H)
  (wj:∀j,GU (F.coeff 1) (x (G j))=0)
  (extra:afD K w W s q T→ₗ[K] (A->K))
  (wb:(∑ i,Fintype.card (FC (f i) s q T))+
    (∑ r,Fintype.card (DG.aap (k r) s (m r) J q (T+s*H)))+
    Fintype.card (ud2 B s JB T H c)+Fintype.card A+
    Fintype.card (SU w (W-wdeg w F) (s-1) q (T-mixed q F) (J-4) d.natDegree (TS d)) <
   Fintype.card (SU w W s q T J d.natDegree (TS d))+
    (∑ i,Fintype.card (FC (f i-n i) (s-1) q (T-H)))+
    Fintype.card (ud7 B s JB T H c db)):
  ∃ (u:afD K w W s q T)(v:Aux K f n s 1 q T H),
   resultant F (source q T u) 1 s≠0/\(alI (ajt d) (source q T u)).natDegree<=J /\
   (∀ i,twOrdGE (localized (x i) (y i) (decode (width q T) u)-
    localized (x i) (y i) fc*akf (decode (alw q (T-H)) (v i))) (f i)) /\
   (∀ r:R,∀ l< m r,∀ j,2*k r+3*s<=2*l+j->j<=J+4*s ->
    ((DG.phi F (x (O r)) (y (O r)) u).coeff j).coeff (2*l)=0) /\
   (∀ r:B,ato (localized (x (G r)) (y (G r)) fc) (a r) (L r) (c r)
    (alc (x (G r)) (y (G r)) u))/\extra u=0:=by
 classical
 let U:=SU w W s q T J d.natDegree (TS d)->K
 let V:=Aux K f n s 1 q T H
 let C:=ud7 B s JB T H c db->K
 let bx:=x∘G
 let S:=y∘G
 let bf (r:B):=localized (bx r) (S r) fc
 let wi:(U×V)→ₗ[K](afD K w W s q T×V):=
  ((aon d w W s q T J).comp (LinearMap.fst K U V)).prod (LinearMap.snd K U V)
 let o:=(aon d w W s q T J).comp
  ((LinearMap.fst K U V).comp (LinearMap.fst K (U×V) C))
 let N:=(primary f n x y fc).comp
  (wi.comp (LinearMap.fst K (U×V) C))
 let D:((U×V)×C)→ₗ[K]((r:R)->DG.aap (k r) s (m r) J q (T+s*H)->K):=
  LinearMap.pi (fun i =>
   (DG.bly F (x (O i)) (y (O i)) (k i) (m i) J (T+s*H)).comp o)
 let E (i:B):C→ₗ[K] ut0 K s JB T H (db i) (c i):=
  LinearMap.pi fun j=>LinearMap.pi fun t=>LinearMap.proj ⟨i,j,t⟩
 let Q (i:B):((U×V)×C)→ₗ[K] bWL K s JB T H (c i):=
  (ug8.urh (bf i) (a i) (L i) (alc (bx i) (S i))).comp
   (o.prod ((E i).comp (LinearMap.snd K (U×V) C)))
 let M:((U×V)×C)→ₗ[K](ud2 B s JB T H c->K):=
  LinearMap.pi fun r=>(LinearMap.proj r.2.2).comp ((LinearMap.proj r.2.1).comp (Q r.1))
 let wf:=N.prod (D.prod (M.prod (extra.comp o)))
 have bz (uvz:(U×V)×C)(h:M uvz=0)(i:B):Q i uvz=0:=by
  funext j t
  exact congrFun h ⟨i,j,t⟩
 let wq:=(LinearMap.fst K U V).comp (LinearMap.fst K (U×V) C)
 have wh:0< w:=by omega
 have wo:=wn ▸ height
 have hf r j:Pl ((bf r).coeff (j+1)) (2*(j+1)) 5 H:=
  umH.bWM.caG (by omega) _ _ (hy (G r)) fc F wn height wl P (wj r) j
 have wd:∀ u,wf u=0->wq u=0->u=0:=by
  rintro⟨⟨u,v⟩,z⟩ eq eu
  have p:primary f n x y fc (aon d w W s q T J u,v)=0:=
   congrArg Prod.fst eq
  change u=0 at eu
  have uu:aon d w W s q T J u=0:=by rw[eu,map_zero]
  have vz:v=0:=brp f n x y fc wh hs hH hy wo ws wa
   (aon d w W s q T J u,v) p uu
  have ez:M ((u,v),z)=0:=congrArg (fun p=>p.2.2.1) eq
  have zz:z=0:=by
   funext ⟨i,j,t⟩
   let g:=alc (w:=w) (W:=W) (s:=s) (q:=q) (T:=T) (bx i) (S i)
   have e:o ((u,v),z)=0:=uu
   have et:=bz ((u,v),z) ez i
   change ug8.urh (bf i) (a i) (L i) g
    (o ((u,v),z),E i z)=0 at et
   rw[e] at et
   have hG (j:ℕ):Pl ((g 0).coeff j) (s+2*j) JB T:=by
    simp only[map_zero,coeff_zero]
    exact(awo _ _ _ _).mp (Submodule.zero_mem _)
   have h:=ug8.caH (bf i) (a i) (L i) g (0,E i z)
    hH (hd i) (wm i) (hf i) (ha i) (hL i) hG et g.map_zero
   exact congrFun (congrFun h j) t
  simp[eu,vz,zz]
 have sz:
   Module.finrank K (Rows K f s q T ×
    (((r:R)->DG.aap (k r) s (m r) J q (T+s*H)->K)×((ud2 B s JB T H c->K)×(A->K))))+
    Module.finrank K (SU w (W-wdeg w F) (s-1) q (T-mixed q F)
     (J-4) d.natDegree (TS d)->K)<Module.finrank K ((U×V)×C):=by
  simp only[Rows,U,V,C,Aux,Module.finrank_prod,Module.finrank_pi,Module.finrank_pi_fintype,
   Finset.card_univ,nsmul_eq_mul]
  simpa only[Nat.add_assoc,Nat.cast_id] using wb
 obtain⟨co,inj⟩:=bWS dn dp w W s q T J hw F we.ne_zero P wp cap
 obtain⟨⟨⟨u,v⟩,z⟩,zero,notBad⟩:=caF wf wq _ co inj wd sz
 let U':=aon d w W s q T J u
 have hp:primary f n x y fc (U',v)=0:=congrArg Prod.fst zero
 have wc:=bWT dn dp w W s q T J hw F we wg P wp u notBad
 have wk:=(u4c dn dp w W s q T J hw u).2.2.2.2
 have r:=u8S dn dp w W s q T J hw u
 refine⟨U',v,r.symm ▸ wc,r.symm ▸ wk,?_,?_,?_,?_⟩
 ·exact uyy f n x y fc wh hs hH hy wo (U',v) hp
 ·have er:D ((u,v),z)=0:=congrArg (fun p=>p.2.1) zero
  intro i l hl j lo hi
  have eo:DG.bly F (x (O i)) (y (O i)) (k i) (m i) J (T+s*H) U'=0:=
   congrFun er i
  exact DG.cpS F (x (O i)) (y (O i)) (k i) (m i) J H wh
   (hy (O i)) height U' eo l j hl lo hi
 ·have eb:M ((u,v),z)=0:=congrArg (fun p=>p.2.2.1) zero
  intro i
  have e:=bz ((u,v),z) eb i
  let g:=alc (w:=w) (W:=W) (s:=s) (q:=q) (T:=T) (bx i) (S i)
  change ug8.urh (bf i) (a i) (L i) g (U',E i z)=0 at e
  have gr j:Pl ((g U').coeff j) (s+2*j) JB T:=by
   rcases wr with h | h
   ·exact(cqM hw (bx i) (S i) (hy (G i)) U' j).mono le_rfl h le_rfl
   ·exact(cN2 dn dp hw (bx i) (S i) (hy (G i)) u j).mono le_rfl h le_rfl
  exact ug8.cqL (bf i) (a i) (L i) g (U',E i z)
   hH (hd i) (hf i) (ha i) (hL i) gr e
 ·exact congrArg (fun p=>p.2.2.2) zero
lemma ioK{A:Type} [Fintype A]{w W WF s q T H J JB:ℕ}
  (hw:1< w)(hs:1<=s)(U:H<=T)(M:W/(w-1)<=JB\/J+s<=JB)
  (x:I->K)(y:I->K[X])(hy:∀ i,(y i).natDegree<=q)
  (h c:I->ℕ)(n:R->I)(k:B->I)(g:R->ℕ)(f:B->ℕ)
  (z:KerDIdx w WF 1->K[X])(F:ContactPoly (Polynomial K))
  (N:F=∑ e,cC (z e)*ucS e.1)(height:mixed q F<=H)
  (G:Irreducible F)(t:F.natDegree=1)(O:contactDeriv F=0)
  (p:Irreducible (adY F))
  (d:K[X][X])(Q:d≠0)(S:(line d d.derivative).IsPrimitive)
  (cap:(alI (ajt d) F).natDegree=4)
  (D:∀ j,(F.coeff j).natDegree<=5)
  (P:∀ i,twOrdGE (localized (x i) (y i) z) (h i))
  (m:∀ i,∃ a b,a+b=h i/\acO (localized (x i) (y i) z) a b≠0)
  (a L:B->Nu K)(db:B->ℕ)
  (hd:∀ i,db i<=JB)(E:∀ i,L i≠0)
  (ha:∀ i,Pl (a i) 0 5 0)(V:∀ i,Pl (L i) 0 (db i) H)
  (C:∀j,GU (F.coeff 1) (x (k j))=0)
  (extra:afD K w W s q T→ₗ[K] (A->K))
  (o:(∑ i,Fintype.card (FC (c i) s q T))+
    (∑ r,Fintype.card (DG.aap (c (n r)) s (g r) J q (T+s*H)))+
    Fintype.card (ud2 B s JB T H f)+Fintype.card A+
    Fintype.card (SU w (W-wdeg w F) (s-1) q (T-mixed q F) (J-4) d.natDegree (TS d)) <
   Fintype.card (SU w W s q T J d.natDegree (TS d))+
    (∑ i,Fintype.card (FC (c i-h i) (s-1) q (T-H)))+
    Fintype.card (ud7 B s JB T H f db)):
  ∃ (u:afD K w W s q T)(v:Aux K c h s 1 q T H),
   resultant F (source q T u) 1 s≠0/\(alI (ajt d) (source q T u)).natDegree<=J /\
   (∀ i,twOrdGE (localized (x i) (y i) (decode (width q T) u)-
    localized (x i) (y i) z*akf (decode (alw q (T-H)) (v i))) (c i)) /\
   (∀ r:R,∀ l< g r,∀ j,2*c (n r)+3*s<=2*l+j->j<=J+4*s ->
    ((DG.phi F (x (n r)) (y (n r)) u).coeff j).coeff (2*l)=0) /\
   (∀ r:B,ato (localized (x (k r)) (y (k r)) z) (a r) (L r) (f r)
    (alc (x (k r)) (y (k r)) u))/\extra u=0:=
 ioL hw hs U M x y hy h c n k g
  (fun r=>c (n r)) f z F N height G t O p d Q S
  cap D P m a L db hd E ha V C extra o
end
end ProximityPrize.SubmissionBinaryLower.MX
end ProofsThinGraded69
namespace ProximityPrize.SubmissionBinaryLower.DC
open ulB Polynomial ubi ubw ucq ufW
open ul7 uf8 ug8
section
open ucK uck ucz DG ujb
open LA ukL Fa BCHKSSubstitutionVanish
open scoped BigOperators Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
local notation (priority:=high) "X" => Polynomial.X
open MX Fe.Gl umc up3
variable {K:Type} [Field K] [CharP K 2]{I R E:Type} [Fintype I] [DecidableEq I] [Fintype R]
lemma iEA{w W WF s q T H J:ℕ}{bonus:K->ℕ}
  (hw:1< w)(hs:1<=s)
  (x:I↪K)(y:I->K[X])(d:R->I)
  (c:Finset I)(f o:ℕ)
  (k m b:I->ℕ)(br:R->ℕ)
  (wq: ∀ i∈c,∃ r,d r=i/\br r=f)
  (ex:E->I)
  (wx: ∀ i,b i≠0 ->
   (∃ r:R,d r=i/\br r=b i)\/(∃ j:E,ex j=i/\o=b i))
  (fc:KerDIdx w WF 1->K[X])(F:ContactPoly (Polynomial K))
  (wf:F=∑ e,cC (fc e)*ucS e.1)(height:mixed q F<=H)
  (wB:Irreducible F)(g:F.natDegree=1)(wt:contactDeriv F=0)
  (we:wdeg w F<=WF)(wA:w-1<=WF)
  (quartic:(F.coeff 1).natDegree=4)
  (wy: ∀ i,twOrdGE (localized (x i) (y i) fc) (k i))
  (wn: ∀ r,k (d r)=2)
  (wi: ∀ r,GU (F.coeff 1) (x (d r))≠0)
  (u:afD K w W s q T)(v:Aux K m k s 1 q T H)
  (M:resultant F (source q T u) 1 s≠0)
  (V:(resultant F (source q T u) 1 s).natDegree<=J+4*s)
  (O: ∀ i,twOrdGE (localized (x i) (y i) (decode (width q T) u)-
    localized (x i) (y i) fc*akf (decode (alw q (T-H)) (v i))) (m i))
  (D: ∀ r,∀ l< br r,∀ j,2*m (d r)+3*s<=2*l+j->j<=J+4*s ->
   ((DG.phi F (x (d r)) (y (d r)) u).coeff j).coeff (2*l)=0)
  (L:E->Nu K)
  (wj:∀j:E,(localized (x (ex j)) (y (ex j)) fc).coeff 0=(X:Nu K)^3*L j)
  (wd:∀j:E,ato (localized (x (ex j)) (y (ex j)) fc)
    ((X:Nu K)^3) (L j) o (alc (x (ex j)) (y (ex j)) u))
  (S:Finset K)(B:K->K[X])(t:K[X])
  (wC:(∀i,ahY (resultant F (source q T u) 1 s) (x i) (y i) (UL (m i) (k i) s)) ->
    (∀k i,(((resultant F (source q T u) 1 s).coeff k).coeff i).natDegree<=T+s*H) ->
    tG (F.resultant (source q T u) 1 s) w<=W+s*(WF-(w-1)) ->
    bBb x S B t bonus F (source q T u)):
  ∃ (Q':BiPoly (Polynomial K))(afx:Finset K),Q'≠0/\Q'.natDegree<=J+4*s /\
   afx.card<=Fintype.card R*H /\
   (∀ j a,((Q'.coeff j).coeff a).natDegree<=T+s*H) /\
   tG Q' w+2*f*c.card<=W+s*(WF-(w-1)) /\
   (∀ i,UL (m i) (k i) s<=
    Da Q' (x i) (y i)+(if i∈c then 2*f else 0)) /\
   ∀ z∉afx,z∈S -> ∀ (N:Finset I),(B z).natDegree<=w->evalContact (ubu F z) (B z)=0 ->
    (∀ i,i∈N↔(B z).eval (x i)=(y i).eval z) ->
    W<(∑ i,if i∈N then 2*m i else 2*b i)+bonus z ->
    BCHKSSubstitutionVanish.triEval Q' z (B z)=0:=by
 classical
 let G:=source q T u
 let Q:=resultant F G 1 s
 have ws:0< w:=by omega
 obtain⟨Gi,Gs,Gw,Gz⟩:=unI ws u
 have wu:F.coeff 1≠0:=by rw[<-g,coeff_natDegree];exact leadingCoeff_ne_zero.mpr wB.ne_zero
 have wh (i:I):ahY Q (x i) (y i) (UL (m i) (k i) s):=by
  change ahY (resultant F G 1 s) (x i) (y i) _
  rw[wf]
  have p:=u2Y ws hs (x i) (y i) fc (decode (width q T) u)
   (decode (alw q (T-H)) (v i)) (wf ▸ wu) (wy i) (O i)
  simpa only[G,source,UL] using p
 have wc:tG Q w<=W+s*(WF-(w-1)):=by
  simpa only[one_mul] using uu4 F G w WF W 1 s we Gw (by simpa using wA)
 have wa (r:R):ahY Q (x (d r)) (y (d r)) (2*m (d r)+3*s):=by
  simpa only[UL,wn r,show (2:ℕ)≠0 by decide,ite_eq_right,ite_false,
   show (2*2-1:ℕ)=3 from rfl,Nat.mul_comm s 3] using wh (d r)
 have wD (i:I)(hi:i∈c):
   C ((X:(Polynomial K)[X])-C (C (x i)))^(2*f)∣Q:=by
  obtain⟨r,hr,hb⟩:=wq i hi
  rw[<-hr,<-hb]
  apply ut1.u5O F G (x (d r)) (y (d r)) (m (d r)) (br r) s J
   g.le Gs wt Gi _ V (wa r) (D r)
  rintro⟨a,h⟩
  exact wi r (by simp[GU,h])
 have wk (r:R):C ((X:(Polynomial K)[X])-C (C (x (d r))))^(2*br r)∣Q:=by
  apply ut1.u5O F G (x (d r)) (y (d r)) (m (d r)) (br r) s J
   g.le Gs wt Gi _ V (wa r) (D r)
  rintro⟨a,h⟩
  exact wi r (by simp[GU,h])
 have U (r:R):al1 (x (d r)) (y (d r)) (F.coeff 1)=
   monomial 4 (und.quartic F (x (d r))):=by
  have h:=wy (d r)
  rw[wn r] at h
  simpa only[und.top F _ _ quartic.le] using
   u9P.form ws (x (d r)) (y (d r)) fc F wf h g wt quartic.le
 obtain⟨afx,count,safe⟩:=u1O.afx F q H height
  (fun r:R=>x (d r)) Finset.univ
  (fun r _=>u1O.cpE F _ _ (wi r) (U r))
 have wp (j a:ℕ):((Q.coeff j).coeff a).natDegree<=T+s*H:=by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  by_contra ne
  have h:=DG.uv9 F G q H T s height Gz a j n ne
  simp only[Nat.zero_mul,Nat.zero_add,Nat.one_mul] at h
  omega
 have ww:afx.card<=Fintype.card R*H:=by simpa only[Finset.card_univ] using count
 obtain⟨Q',qn,eq⟩:=a2h x c f Q M wD
 have ln:=bnv x c f
 have qp:Q'.natDegree<=J+4*s:=by
  change Q.natDegree<=J+4*s at V
  rw[eq,natDegree_mul ln qn] at V
  omega
 have wm:tG Q' w+2*f*c.card<=W+s*(WF-(w-1)):=by
  have h:tG Q w<=W+s*(WF-(w-1)):=wc
  rw[eq,uwM _ _ _ ln qn,b9V,add_comm] at h
  exact h
 refine⟨Q',afx,qn,qp,ww,u8K Q _ Q' M eq _ wp,wm,?_,?_⟩
 ·intro i
  have hr:=cpG x c f i (y i) Q Q' qn eq
  have ho:UL (m i) (k i) s<=Da Q (x i) (y i):=by
   apply(aOZ M _ _ _).mp
   exact wh i
  omega
 ·intro z hz zS N pd wg wb wv
  let P:=B z
  let n (i:I):=if i∈N then 2*m i else 2*b i
  have wz (i:I):(X-C (x i))^(n i)∣evalContact (ubu G z) P:=by
   by_cases h:i∈N
   ·rw[show n i=2*m i by simp only[n,ite_eq_left h]]
    exact urK.al6 (x i) (y i) z P fc (decode (width q T) u)
     (akf (decode (alw q (T-H)) (v i))) (m i) (O i) (wf ▸ wg) ((wb i).mp h)
   simp only[n,ite_eq_right h]
   by_cases b0:b i=0
   ·simp[b0]
   have hh: ¬P.eval (x i)=(y i).eval z:=fun eq=>h ((wb i).mpr eq)
   rcases wx i b0 with ⟨r,hr,dR⟩|⟨j,he,dE⟩
   case inr=>
    have wr:o=b (ex j):=dE.trans (congrArg b he).symm
    rw[<-he,<-wr]
    exact u9N.cpB (x (ex j)) (y (ex j)) z P fc (decode (width q T) u)
     3 o (L j) (wj j) (wd j) (wf ▸ wg) (he.symm ▸ hh)
   have wr:br r=b (d r):=dR.trans (congrArg b hr).symm
   rw[<-hr,<-wr]
   exact und.cpF F G (x (d r)) (y (d r)) z P s (br r)
    g.le Gs wg (U r) (safe z hz r (Finset.mem_univ _)) (hr.symm ▸ hh) (wk r)
  have dG:=uy6 w W hw.le (ubu G z) P pd (urK.uzR w W G Gw z)
  obtain⟨A,an,ab,_,ac,ad⟩:=wC wh wp wc z zS wg
  have wl:evalContact (ubu G z) P=0:=by
   obtain⟨L,el⟩:=ad
   change evalContact (ubu G z) P=A*L at el
   rw[el] at dG ⊢
   by_cases ln:L=0
   ·simp[ln]
   rw[natDegree_mul an ln] at dG
   have wE (i:I):(X-C (x i))^(n i)∣L:=by
    have r:=wz i
    rw[el] at r
    exact(ac i).pow_left.dvd_of_dvd_mul_left r
   change W<(∑ i,n i)+bonus z at wv
   exact False.elim (ln (ueP.cNe x L n wE (by omega)))
  have wo:BCHKSSubstitutionVanish.triEval Q z P=0:=
   uxP F G 1 s g.le Gs (by omega) z P wg wl
  rw[eq,uiw.u89] at wo
  exact(mul_eq_zero.mp wo).resolve_left (b0l x c f z P)
end
end ProximityPrize.SubmissionBinaryLower.DC
namespace ProximityPrize.SubmissionBinaryLower.MX
open Polynomial ubi ubw ucq
open DC
section
open ucK uck ucz DG ujb
open LA ukL Sc Fa BCHKSSubstitutionVanish
open scoped BigOperators Classical
set_option maxHeartbeats 2600000
set_option maxRecDepth 5500
local notation (priority:=high) "X" => Polynomial.X
open LG BE sY
open Fe.Gl umc up3
variable {K:Type} [Field K] [CharP K 2]{I R E:Type} [Fintype I] [DecidableEq I] [Fintype R] [Fintype E]
private lemma i9Q(n:ℕ)(h:n<=5):
  Pl ((X:Nu K)^n) 0 5 0:=by
 have o:ukd.auG (aee:LocalPoly (Polynomial K)) 0 1 0:=
  ukd.aOD
 have b:=(o.pow n) 0
 change Pl (((Polynomial.C (X:Nu K))^n).coeff 0) _ _ _ at b
 rw[<-map_pow,coeff_C_zero] at b
 exact b.mono (by simp) (by simpa using h) (by simp)
lemma ikU{A:Type} [Fintype A]{w W WF s q T H J JB h:ℕ}{bonus:K->ℕ}
  (hw:1< w)(hs:1<=s)(hH:H<=T)(wl:W/(w-1)<=JB\/J+s<=JB)
  (x:I↪K)(y:I->K[X])(n:R->I)(ex:E->I)
  (c:Finset I)(l:ℕ)
  (k m b:I->ℕ)(br:R->ℕ)(f:ℕ)
  (U: ∀ i∈c,∃ r,n r=i/\br r=l)
  (wi: ∀ i,b i≠0 ->
   (∃ r:R,n r=i/\br r=b i)\/(∃ r:E,ex r=i/\f=b i))
  (fc:KerDIdx w WF 1->K[X])(F:ContactPoly (Polynomial K))
  (we:F=∑ e,cC (fc e)*ucS e.1)(height:mixed q F<=H)
  (wg:Irreducible F)(o:F.natDegree=1)(wf:contactDeriv F=0)
  (C:wdeg w F<=WF)(wm:w-1<=WF)
  (M:(F.coeff 1).natDegree=4)
  (wj: ∀ i,twOrdGE (localized (x i) (y i) fc) (k i))
  (wb: ∀ j,(F.coeff j).natDegree<=5)
  (V:Irreducible (adY F))
  (p: ∀ i,∃ a b,a+b=k i/\acO (localized (x i) (y i) fc) a b≠0)
  (hy: ∀ i,(y i).natDegree<=q)
  (d:K[X][X])(dn:d≠0)(dp:(line d d.derivative).IsPrimitive)
  (cap:(alI (ajt d) F).natDegree=4)
  (wh: ∀ r,k (n r)=2)
  (wk: ∀ r,GU (F.coeff 1) (x (n r))≠0)
  (L:E->Nu K)(db:E->ℕ)
  (hd: ∀ i,db i<=JB)(wd: ∀ i,L i≠0)
  (hL: ∀ i,Pl (L i) 0 (db i) H)
  (O: ∀ r,(localized (x (ex r)) (y (ex r)) fc).coeff 0=
   (X:Nu K)^3*L r)
  (wa: ∀j,GU (F.coeff 1) (x (ex j))=0)
  (S:Finset K)(g:K->K[X])(t:K[X])(P:Finset I)
  (D:∀i∈P,h<=UL (m i) (k i) s)
  (wn:azj A F x y P S g t s (J+4*s) w (W+s*(WF-(w-1))) (T+s*H) h bonus)
  (N:(∑ i,Fintype.card (FC (m i) s q T))+
    (∑ r:R,Fintype.card (DG.aap (m (n r)) s (br r) J q (T+s*H)))+
    Fintype.card (ud2 E s JB T H (fun _=>f))+Fintype.card A+
    Fintype.card (SU w (W-wdeg w F) (s-1) q (T-mixed q F) (J-4) d.natDegree (TS d)) <
   Fintype.card (SU w W s q T J d.natDegree (TS d))+
    (∑ i,Fintype.card (FC (m i-k i) (s-1) q (T-H)))+
    Fintype.card (ud7 E s JB T H (fun _=>f) db)):
  ∃ (Q':BiPoly (Polynomial K))(afx:Finset K),Q'≠0/\Q'.natDegree<=J+4*s /\
   afx.card<=Fintype.card R*H /\
   (∀ j a,((Q'.coeff j).coeff a).natDegree<=T+s*H) /\
   tG Q' w+2*l*c.card<=W+s*(WF-(w-1)) /\
   (∀ i,UL (m i) (k i) s<=
    Da Q' (x i) (y i)+(if i∈c then 2*l else 0)) /\
   ∀ z∉afx,z∈S -> ∀ (fits:Finset I),(g z).natDegree<=w->evalContact (ubu F z) (g z)=0 ->
    (∀ i,i∈fits↔(g z).eval (x i)=(y i).eval z) ->
    W<(∑ i,if i∈fits then 2*m i else 2*b i)+bonus z ->
    BCHKSSubstitutionVanish.triEval Q' z (g z)=0:=by
 obtain⟨av,lv⟩:=wn
 obtain⟨u,v,proper,capG,primary,rtests,etests,hit⟩:=ioK hw hs hH wl x y hy k m n ex br (fun _=>f)
  fc F we height wg o wf V d dn dp cap wb wj p (fun _=>(X:Nu K)^3) L db hd wd
  (fun _=>i9Q 3 (by decide)) hL wa (av.comp (raw F w W s q T)) N
 have gs:=(unI ((by decide:0<1).trans hw) u).2.1
 have B:(resultant F (source q T u) 1 s).natDegree<=J+4*s:=
  LG.bWU (R:=K[X][X]) (F:=FractionRing K[X][X])
   (ajt d) F (source q T u) s J o gs cap.le capG
 refine iEA hw hs x y n c l f k m b br U ex wi fc F we height wg o wf
  C wm M wj wh wk u v proper B primary rtests L O etests S g t ?_
 intro ho zz wc
 let G:=source q T u
 let Q:=F.resultant G 1 s
 refine lv G gs (unI ((by decide:0<1).trans hw) u).1 Q rfl B zz ?_ ?_ hit
 ·intro j
  by_cases hj:Q.coeff j=0
  ·simp[hj]
  exact Nat.le_sub_of_add_le ((ukg Q w j hj).trans wc)
 exact fun i hi a b hh=>ho i a b (hh.trans_le (D i hi))
end
end ProximityPrize.SubmissionBinaryLower.MX
namespace ProximityPrize.SubmissionBinaryLower.DC
open Polynomial ubi ubw ucq
open ucK uck ucz DG
open ufW Fa
open scoped BigOperators Classical
section
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open MX LA KW Fe.Gl
namespace cbz
section
def height(d k:ℕ):ℕ:=
 (23891184395+337292195*d-1048575*k-1978458*(14262-k))/2+1
def ant(a b c e:ℤ)(k:ℕ):ℤ:=
 let n:ℤ:=k
 a*c*(n-1)*n*(2*n-1)+3*(a*e+b*c)*n*(n-1)+6*b*e*n
lemma delta(a b c e:ℤ)(k:ℕ):
  ant a b c e (k+1)-ant a b c e k=6*(a*k+b)*(c*k+e):=by
 dsimp only[ant]
 push_cast
 ring
def uji(d k:ℕ):ℤ:=(4105-free 1662 821 k:ℕ)*(height d k:ℤ)
lemma uoq(d i j:ℕ)(a b c e:ℤ)(g:i<=j)
  (bound:∀k∈Finset.Ico i j,
   (4:ℤ)*(4105-free 1662 821 k:ℕ)<=a*k+b/\2*(height d k:ℤ)<=c*k+e):
  48*(∑k∈Finset.Ico i j,uji d k)<=ant a b c e j-ant a b c e i:=by
 rw[<-Finset.sum_Ico_sub (ant a b c e) g,Finset.mul_sum]
 refine Finset.sum_le_sum fun k f=>?_
 rw[delta]
 unfold uji
 obtain⟨l,r⟩:=bound k f
 have t:=mul_le_mul l r (by positivity) (le_trans (by positivity) l)
 linarith only[t]
set_option maxHeartbeats 1300000 in
lemma u88(d:ℕ)(h:36<=d):
  ∑ k∈Finset.range 19222,uji d k<=151656676627315433+9841280198941182*(d:ℤ):=by
 have z: ∑ k∈Finset.range 3364,uji d k=0:=by
  refine Finset.sum_eq_zero fun k a=>?_
  rw[Finset.mem_range] at a
  have e:4105-free 1662 821 k=0:=by unfold free;omega
  simp[uji,e]
 let e:ℤ:=23891184397+337292195*(d:ℤ)
 let f:ℤ:=e-1978458*14262
 have b:=uoq d 3364 6648 5 (-16820) 929883 f (by decide)
  (fun k a=>by rw[Finset.mem_Ico] at a;dsimp[free,height,f,e];omega)
 have c:=uoq d 6648 14262 0 16420 929883 f (by decide)
  (fun k a=>by rw[Finset.mem_Ico] at a;dsimp[free,height,f,e];omega)
 have g:=uoq d 14262 19222 0 16420 (-1048575) e (by decide)
  (fun k a=>by rw[Finset.mem_Ico] at a;dsimp[free,height,e];omega)
 rw[<-Finset.sum_range_add_sum_Ico (uji d) (show 14262<=19222 by decide),
  <-Finset.sum_range_add_sum_Ico (uji d) (show 6648<=14262 by decide),
  <-Finset.sum_range_add_sum_Ico (uji d) (show 3364<=6648 by decide),z]
 unfold ant at b c g
 dsimp[e,f] at b c g
 linarith only[b,c,g]
end
section
abbrev utV(q d:ℕ):=rows 1662 821 19221 q (height d)
lemma u8F(q d:ℕ)(a:36<=d):
  (2:ℤ)*Fintype.card (utV q d)<=q*(303313353254630866+19682560397882364*(d:ℤ)):=by
 have E:Fintype.card (utV q d)=(∑ k∈Finset.range 19222,(4105-free 1662 821 k)*height d k)*q:=by
  unfold utV rows
  rw[Fintype.card_sigma,<-Fin.sum_univ_eq_sum_range,Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _=>by rw[Fintype.card_prod,Fintype.card_fin,Fintype.card_prod,
   Fintype.card_fin,Fintype.card_fin,mul_comm q _,<-mul_assoc]
 rw[E]
 push_cast
 have h:=mul_le_mul_of_nonneg_left (u88 d a) (Nat.cast_nonneg (α:=ℤ) q)
 unfold uji at h
 linarith only[h]
end
end cbz
end
end
end ProximityPrize.SubmissionBinaryLower.DC
namespace ProximityPrize.SubmissionBinaryLower.cr7
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY jF)
open ubi ubw ucq ucZ
open ucK uck ucz LA Sc Sf
open ucb LG BE sY
open MX lY Og
open KW (TB MY qJ)
open BE (jS)
open udj (regular three)
open ueK (exceptional)
open ucg (count ueQ)
open ubx (A linePow)
open udD (G_val)
open Ef (tM HV)
open Fa (GU Da)
open Fe.Gl (tG)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private lemma u8s:oN 1048575 1662 12573 1663 = ![1383616,1533046528,0,1607513496574336,2004167451854053408,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private lemma fyx:oN 1048575 1662 12573 12573 = ![19521491,130629374568,0,136974680603076316,1154128846671174846703,0,0,0]:=by
 apply Iq 1048575 1662 12573 1663 5455 0 1662 0 1663 0 0 (by decide) _ _ u8s
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma fyy:oN 1048575 1662 12573 12574 = ![19523153,130650270894,0,136996591966731475,1154404338246411160810,0,0,0]:=by
 rw[show (12574:ℕ)=12573+1 by decide,Xp,fyx]
 decide+kernel
lemma Vi:oN 1048575 1662 12573 14236 = ![20904275,148780949672,765831872,156007966936089372,1404198398366493807503,10764042630345807712,10265401697408,636597570752]:=by
 apply Iq 1048575 1662 12573 12574 831 1 1662 2 1660 2 (-2) (by decide) _ _ fyy
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma u6V:oN 1048575 1661 12569 1662 = ![1381953,1530282622,0,1604615335222339,1999350707687034394,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private lemma fx1:oN 1048575 1661 12569 12570 = ![19505595,130489060000,0,136827550277203555,1152609871816559450470,0,0,0]:=by
 apply Iq 1048575 1661 12569 1662 5454 0 1661 0 1662 0 0 (by decide) _ _ u6V
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma fx2:oN 1048575 1661 12569 14230 = ![20885055,148591943490,764450750,155809779805208265,1401938538090465644775,10741023336414994315,10243448764880,635067288130]:=by
 apply Iq 1048575 1661 12569 12570 830 1 1660 2 1660 2 (-2) (by decide) _ _ fx1
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
lemma VA:oN 1048575 1661 12569 14231 = ![20885055,148591943490,764450750,155809779805208265,1401938538090465644775,10741023336414994315,10243448764880,635067288130]:=by
 rw[show (14231:ℕ)=14230+1 by decide,Xp,fx2]
 decide+kernel
def g:sN.qZ:=
 ⟨4234,1662,831,1212,404,12573,19221,20661003182,428761387,337140171,337209975,4579999999900000000,true,68624131796,2,⟨true,1318,9722766758,136,100,427746,13550133633,23270803239,0,0⟩,⟨true,1318,9722766758,136,100,427746,13550133633,39767627645,0,0⟩,20904275,148780949672,765831872,156007966936089372,1404198398366493807503,10764042630345807712,10265401697408,636597570752,20885055,148591943490,764450750,155809779805208265,1401938538090465644775,10741023336414994315,10243448764880,635067288130,24724223184,84447969242317,24711948811,84396597190609,24699259520,84337039269712,30125464622,110900384131429,30082216762,110690196999741,36424118991,144339864290010,36374599355,144082032925322,42556027098,179345776384853,42483893365,178941810910982⟩
lemma jmu:sN.Cert g:=by
 refine⟨Vi,VA,by decide+kernel,by decide+kernel,.inr (by decide+kernel),by decide+kernel,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·exact lK.oO 4234 1662 24724223184 84447969242317 (by decide+kernel) (by decide+kernel)
 ·exact lK.oO 4234 1661 24711948811 84396597190609 (by decide+kernel) (by decide+kernel)
 ·exact lK.oO 4233 1661 24699259520 84337039269712 (by decide+kernel) (by decide+kernel)
 ·exact lK.oO 4638 1662 30125464622 110900384131429 (by decide+kernel) (by decide+kernel)
 ·exact lK.oO 4636 1661 30082216762 110690196999741 (by decide+kernel) (by decide+kernel)
 ·exact lK.oO 5065 1662 36424118991 144339864290010 (by decide+kernel) (by decide+kernel)
 ·exact lK.oO 5063 1661 36374599355 144082032925322 (by decide+kernel) (by decide+kernel)
 ·exact lK.oO 5446 1662 42556027098 179345776384853 (by decide+kernel) (by decide+kernel)
 ·exact lK.oO 5443 1661 42483893365 178941810910982 (by decide+kernel) (by decide+kernel)
end ProximityPrize.SubmissionBinaryLower.cr7
namespace ProximityPrize.SubmissionBinaryLower.cr7
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY jF)
open ubi ubw ucq ucZ
open ucK uck ucz LA Sc Sf
open ucb LG BE sY
open MX lY Og
open KW (TB MY qJ)
open BE (jS)
open udj (regular three)
open ueK (exceptional)
open ucg (count ueQ)
open ubx (A linePow)
open udD (G_val)
open Ef (tM HV)
open Fa (GU Da)
open Fe.Gl (tG)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
open sN
def d0(c:qZ)(q T H:ℕ):ℤ:=(qZ.UC 35182699059 137540333900817 35164756936 137457025969109 q T H-(qZ.UC c.rkB0s c.lmB0s c.rkB0c c.lmB0c q T H))
def d1(c:qZ)(q T H:ℕ):ℤ:=(qZ.UC 35182699059 137540333900817 35149575395 137374496979962 q T H-(qZ.UC c.rkB0s c.lmB0s c.rkB1c c.lmB1c q T H))
def bsv(q:ℕ)(b:ℤ):ℤ:=(q:ℤ)*(303313353254630866+19682560397882364*(b+11))
def OT(c:qZ)(q H h:ℕ)(t n m v E tau B J b:ℤ):ℤ:=
 let W:=c.OO n m v E+1500*J+B
 c.afL q h W tau-c.afK q H h W (t+5242874) tau -
  2*(c.bca q H n m v (2097152-n-m-v-E) E+n*d0 c q (c.aux1*q) H+J*d1 c q (c.aux1*q) H)-bsv q b
def aZM(t n m v E tau B J b:ℤ):Prop:=
 30220384503303 < 100000000*t+188713985*n+121484758*m-107153680*v+4750906*E-6613253*tau+
  92028*B+59898830*J-279541590*b
lemma jWV(t n m v E tau B J b:ℤ)(j:0<=n)(h:0<=m)(l:0<=v)(f:0<=E)(k:0<=tau)(c:0<=B)(d:0<=J)(e:0<=b)
 (a:aZM t n m v E tau B J b):0 < OT g 1 5 0 t n m v E tau B J b:=by
 unfold aZM at a
 norm_num[OT,d0,d1,qZ.OO,qZ.afL,qZ.afK,qZ.bca,qZ.UC,bsv,qZ.aPe,MY,qZ.aec,qZ.aiZ,g]
 linarith
lemma jWW(t n m v E tau B J b:ℤ)(j:0<=n)(h:0<=m)(l:0<=v)(f:0<=E)(k:0<=tau)(c:0<=B)(d:0<=J)(e:0<=b)
 (a:aZM t n m v E tau B J b):0 < OT g 1 42 0 t n m v E tau B J b:=by
 unfold aZM at a
 norm_num[OT,d0,d1,qZ.OO,qZ.afL,qZ.afK,qZ.bca,qZ.UC,bsv,qZ.aPe,MY,qZ.aec,qZ.aiZ,g]
 linarith
lemma jWX(t n m v E tau B J b:ℤ)(j:0<=n)(h:0<=m)(l:0<=v)(f:0<=E)(k:0<=tau)(c:0<=B)(d:0<=J)(e:0<=b)
 (a:aZM t n m v E tau B J b):0 < OT g 1 42 37 t n m v E tau B J b:=by
 unfold aZM at a
 norm_num[OT,d0,d1,qZ.OO,qZ.afL,qZ.afK,qZ.bca,qZ.UC,bsv,qZ.aPe,MY,qZ.aec,qZ.aiZ,g]
 linarith
lemma jWY(t n m v E tau B J b:ℤ)(j:0<=n)(h:0<=m)(l:0<=v)(f:0<=E)(k:0<=tau)(c:0<=B)(d:0<=J)(e:0<=b)
 (a:aZM t n m v E tau B J b):0 < OT g 2 10 0 t n m v E tau B J b:=by
 unfold aZM at a
 norm_num[OT,d0,d1,qZ.OO,qZ.afL,qZ.afK,qZ.bca,qZ.UC,bsv,qZ.aPe,MY,qZ.aec,qZ.aiZ,g]
 linarith
lemma jWZ(t n m v E tau B J b:ℤ)(j:0<=n)(h:0<=m)(l:0<=v)(f:0<=E)(k:0<=tau)(c:0<=B)(d:0<=J)(e:0<=b)
 (a:aZM t n m v E tau B J b):0 < OT g 2 84 0 t n m v E tau B J b:=by
 unfold aZM at a
 norm_num[OT,d0,d1,qZ.OO,qZ.afL,qZ.afK,qZ.bca,qZ.UC,bsv,qZ.aPe,MY,qZ.aec,qZ.aiZ,g]
 linarith
lemma jW0(t n m v E tau B J b:ℤ)(j:0<=n)(h:0<=m)(l:0<=v)(f:0<=E)(k:0<=tau)(c:0<=B)(d:0<=J)(e:0<=b)
 (a:aZM t n m v E tau B J b):0 < OT g 2 84 74 t n m v E tau B J b:=by
 unfold aZM at a
 norm_num[OT,d0,d1,qZ.OO,qZ.afL,qZ.afK,qZ.bca,qZ.UC,bsv,qZ.aPe,MY,qZ.aec,qZ.aiZ,g]
 linarith
lemma jTi(q H h:ℕ)(x:q=1\/q=2)(z:5*q<=H)(y:H<=42*q)(u:h+5*q<=H)
 (t n m v E tau B J b:ℤ)(o:0<=n)(l:0<=m)(r:0<=v)(k:0<=E)(p:0<=tau)(d:0<=B)(f:0<=J)(j:0<=b)
 (c:aZM t n m v E tau B J b):0 < OT g q H h t n m v E tau B J b:=by
  have A:0 < OT g q (5*q) 0 t n m v E tau B J b/\0 < OT g q (42*q) 0 t n m v E tau B J b/\0 < OT g q (42*q) (37*q) t n m v E tau B J b:=by
   rcases x with rfl|rfl
   ·exact⟨jWV t n m v E tau B J b o l r k p d f j c,jWW t n m v E tau B J b o l r k p d f j c,jWX t n m v E tau B J b o l r k p d f j c⟩
   ·exact⟨jWY t n m v E tau B J b o l r k p d f j c,jWZ t n m v E tau B J b o l r k p d f j c,jW0 t n m v E tau B J b o l r k p d f j c⟩
  obtain⟨p0,p1,p2⟩:=A
  have C:37*(q:ℤ)*OT g q H h t n m v E tau B J b =
     (42*(q:ℤ)-H)*OT g q (5*q) 0 t n m v E tau B J b +
     ((H:ℤ)-5*q-h)*OT g q (42*q) 0 t n m v E tau B J b +
     (h:ℤ)*OT g q (42*q) (37*q) t n m v E tau B J b:=by
    unfold OT d0 d1 qZ.afL qZ.afK qZ.bca qZ.UC;push_cast;ring
  have D:0 < q:=by rcases x with rfl | rfl<;>decide
  have a:0<=42*(q:ℤ)-H:=by omega
  have b:0<=(H:ℤ)-5*q-h:=by omega
  have w:0<=(h:ℤ):=by omega
  by_contra! s
  have left:=mul_nonpos_of_nonneg_of_nonpos (by positivity:0<=37*(q:ℤ)) s
  rcases(show 0 < 42*(q:ℤ)-H\/0 < (H:ℤ)-5*q-h\/0 < (h:ℤ) by omega) with e | e | e
  ·have:=mul_pos e p0;have:=mul_nonneg b p1.le;have:=mul_nonneg w p2.le;omega
  ·have:=mul_nonneg a p0.le;have:=mul_pos e p1;have:=mul_nonneg w p2.le;omega
  ·have:=mul_nonneg a p0.le;have:=mul_nonneg b p1.le;have:=mul_pos e p2;omega
private lemma aY5:A=1476421:=rfl
private lemma aRx:0 < 1476421:=by decide+kernel
private lemma bgT:(wY-1:ℕ)=1048574:=by decide+kernel
private lemma hwY1:1 < wY:=by decide+kernel
private lemma uf1(c:qZ)(j:1<=c.b)(d n₀ n₁ n₃ E:ℕ)(f:n₀+n₁+n₃+d+E=2097152):
    ((2*(c.b*1476421+c.r*d+c.t*n₃+c.e*E)-1:ℕ):ℤ) =
     c.OO n₀ n₁ n₃ E:=by
  have a:1<=c.b*1476421:=Nat.mul_pos j aRx
  have g:1<=2*(c.b*1476421+c.r*d+c.t*n₃+c.e*E):=
    Nat.le_trans a (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _)
      (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_mul_of_pos_left _ (by decide)))))
  have h:1<=2*(c.b*1476421+c.r*2097152):=
    Nat.le_trans a (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_mul_of_pos_left _ (by decide)))
  unfold qZ.OO
  rw[Nat.cast_sub g,Nat.cast_sub h]
  have k:(d:ℤ)=2097152-n₀-n₁-n₃-E:=by omega
  push_cast;rw[k];ring
noncomputable def dep (c:qZ){a b:I->K}{q:ℕ}(f:Model a b q)(U:Finset I)(i:I):ℕ:=
 c.Ie f i+(if f.k i=0 then 750 else 0)+(if i∈U then 750 else 0)
noncomputable def W77 (c:qZ){a b:I->K}{q:ℕ}(f:Model a b q)(U:Finset I)(B:ℕ):ℕ:=
 c.weight f+1500*U.card+B
lemma aZv(c:qZ){a d:I->K}{q:ℕ}(f:Model a d q)(U:Finset I)(i:I):
 dep c f U i<=c.b+c.r+c.t+c.e+1500:=by
 unfold dep qZ.Ie;split_ifs<;>omega
private lemma ugm(c:qZ){x y:I->K}{q:ℕ}(f:Model x y q)(T H:ℕ)(U:Finset I)(A:∀i∈U,f.k i=1)(w: ∀ i,f.k i<=3):
    (∑ i:I,c.LU q T H (dep c f U i) (f.k i)) =
     (count f.k 0:ℤ)*c.LU q T H (c.b+750) 0 +
     (count f.k 1:ℤ)*c.LU q T H c.b 1 +
     (tM f:ℤ)*c.LU q T H (c.b+c.e) 2 +
     ((regular f).card:ℤ)*c.LU q T H (c.b+c.r) 2 +
     (count f.k 3:ℤ)*c.LU q T H (c.b+c.t) 3 +
     (U.card:ℤ)*(c.LU q T H (c.b+750) 1-c.LU q T H c.b 1):=by
  classical
  let p:=Finset.univ.filter fun i:I=>f.k i=0
  let s:=Finset.univ.filter fun i:I=>f.k i=1
  let j:=OL f
  let l:=regular f
  let u:=Finset.univ.filter fun i:I=>f.k i=3
  have n: ∀ i:I,
      c.LU q T H (dep c f U i) (f.k i) =
      (if i∈p then c.LU q T H (c.b+750) 0 else 0) +
      (if i∈s then c.LU q T H c.b 1 else 0) +
      (if i∈j then c.LU q T H (c.b+c.e) 2 else 0) +
      (if i∈l then c.LU q T H (c.b+c.r) 2 else 0) +
      (if i∈u then c.LU q T H (c.b+c.t) 3 else 0) +
      (if i∈U then c.LU q T H (c.b+750) 1-c.LU q T H c.b 1 else 0):=by
    intro i;have B:=w i
    have g (h:f.k i≠2):i ∉ regular f:=fun hr=>h (Finset.mem_filter.mp hr).2.1
    have d (h:f.k i≠2):i ∉ OL f:=fun he=>h (Finset.mem_filter.mp he).2.1
    have a (h:f.k i≠3):i ∉ three f:=fun ht=>h (Finset.mem_filter.mp ht).2
    have z (ne:f.k i≠1):i∉U:=fun hi=>ne (A i hi)
    interval_cases hki:f.k i
    · have o:=g (by decide);have ne:=d (by decide);have v:=a (by decide)
      simp[p,s,j,l,u,hki,o,ne,v,dep,qZ.Ie,z (by omega)]
    · have o:=g (by decide);have ne:=d (by decide);have v:=a (by decide)
      by_cases hi:i∈U<;>simp[p,s,j,l,u,hki,o,ne,v,dep,qZ.Ie,hi]<;>ring
    · have v:=a (by decide)
      by_cases m:exceptional f i
      · have o:i ∉ regular f:=fun hr=>(Finset.mem_filter.mp hr).2.2 m
        have he:i∈OL f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki,m⟩
        simp[p,s,j,l,u,hki,o,he,v,dep,qZ.Ie,z (by omega)]
      · have hr:i∈regular f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki,m⟩
        have he:i ∉ OL f:=fun h=>m (Finset.mem_filter.mp h).2.2
        simp[p,s,j,l,u,hki,hr,he,v,dep,qZ.Ie,z (by omega)]
    · have o:=g (by decide);have ne:=d (by decide)
      have ht:i∈three f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki⟩
      simp[p,s,j,l,u,hki,o,ne,ht,dep,qZ.Ie,z (by omega)]
  simp only[n,Finset.sum_add_distrib, <- Finset.sum_filter,
    Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
  dsimp only[p,s,j,l,u]
  rw[ud4];rfl
lemma dLH(c:qZ)(a:c=g):rankKerD (c.b+750) (c.s)=35182699059/\tH (c.b+750) (c.s)=137540333900817:=by
 subst c;exact lK.oO 4984 1662 35182699059 137540333900817 (by decide+kernel) (by decide+kernel)
lemma gla(c:qZ)(a:c=g):rankKerD (c.b+750-0) (c.s-1)=35164756936/\tH (c.b+750-0) (c.s-1)=137457025969109:=by
 subst c;exact lK.oO 4984 1661 35164756936 137457025969109 (by decide+kernel) (by decide+kernel)
lemma glb(c:qZ)(a:c=g):rankKerD (c.b+750-1) (c.s-1)=35149575395/\tH (c.b+750-1) (c.s-1)=137374496979962:=by
 subst c;exact lK.oO 4983 1661 35149575395 137374496979962 (by decide+kernel) (by decide+kernel)
lemma iYG{c:qZ}(o:c=g)(j:Cert c){wa wb:I->K}{q:ℕ}(hq:q=1\/q=2)
    (f:Model wa wb q)(z:Xo f)(C: ∀ i,f.k i<=3)(hi:f.WF<=5677590)
    (d:K[X][X])(wh:IsReduced ((f.F.coeff 1).coeff 4) d)
    (U:Finset I)(wg:∀i∈U,f.k i=1)(B b:ℕ)
    (w:1048575*(c.J+c.s)+c.s*d.natDegree<=W77 c f U B)
    (M:1048575*((c.J-4)+(c.s-1))+(c.s-1)*d.natDegree<=W77 c f U B-f.WF)
    (W:aZM ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (tM f) d.natDegree B U.card b):
    let H:=mixed q f.F;let h:=TS d;let T:=c.aux1*q
    H<=T /\
    (2*(Fintype.card (SU wY (W77 c f U B-f.WF) (c.s-1) q (T-H) (c.J-4) d.natDegree h):ℤ) +
      2*((∑ i,(Fintype.card (FC (dep c f U i) c.s q T):ℤ)) -
           (∑ i,(Fintype.card (FC (dep c f U i-f.k i) (c.s-1) q (T-H)):ℤ)) +
           ((regular f).card:ℤ)*((c.aPe:ℤ)*((T:ℤ)+c.s*H+1)-(if c.isTight then (c.ttB:ℤ)*q else 0)) +
           (tM f:ℤ)*(2*c.aec*((T:ℤ)+1)+c.aiZ*H))+bsv q b <
     2*(Fintype.card (SU wY (W77 c f U B) c.s q T c.J d.natDegree h):ℤ)):=by
  classical
  have N:=of_decide_eq_true j.hok
  have hb:1<=c.b:=N.1
  have S:2<=c.s:=N.2.1
  have wj:5<=c.J:=N.2.2.1
  have y:42<=c.aux1:=N.2.2.2.2.2.2.2.1
  have wf:5677590<=2*(c.b*1476421)-1:=N.2.2.2.2.2.2.2.2.1
  have wc:c.J+43*c.s<=c.aux1:=N.2.2.2.2.2.2.2.2.2.1
  have l:c.s+2*(c.b+c.r+c.t+c.e+1500)+42<=c.aux1:=by rw[o];decide+kernel
  let H:=mixed q f.F
  let h:=TS d
  let T:=c.aux1*q
  have height:H<=42*q:=z.height
  have hT:H<=T:=by
    have:42*q<=c.aux1*q:=Nat.mul_le_mul_right q y
    clear*-height this T;omega
  have n:h+5*q<=H:=
    (ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d wh).2.2
  have wd:5*q<=H:=Nat.le_trans (Nat.le_add_left _ _) n
  obtain⟨part,h3⟩ := ugn f C
  have G:(W77 c f U B:ℤ)=c.OO (count f.k 0) (count f.k 1) (count f.k 3) (tM f)+1500*U.card+B:=by
    unfold W77 qZ.weight;rw[aY5,h3,ud4]
    push_cast
    rw[uf1 c hb (regular f).card _ _ _ _ part]
  have x:f.WF<=W77 c f U B:=by
    have:1048575*(c.J+c.s)>=5677590:=by rw[o];decide+kernel
    clear*-w hi this;omega
  have wk:1<=q:=by rcases hq with rfl | rfl<;>decide
  have sr:q*(c.J+c.s)+h*c.s<=T+1:=by
    clear*-n height T o hq
    simp only[T,o]
    change q*(12573+1662)+h*1662<=337140171*q+1
    omega
  have cr:q*((c.J-4)+(c.s-1))+h*(c.s-1)<=T-H+1:=by
    clear*-n height T o hq
    simp only[T,o]
    change q*((12573-4)+(1662-1))+h*(1662-1)<=337140171*q-H+1
    omega
  have V:ag4 1048575 (W77 c f U B) c.s q T c.J d.natDegree h 1 <=
      2*(Fintype.card (SU wY (W77 c f U B) c.s q T c.J d.natDegree h):ℤ):=by
    rw[uf2 _ _ _ _ _ _ _ _ hwY1]
    exact(ufl 1048575 (W77 c f U B) c.s q T c.J d.natDegree h (by decide)
      (by simpa only[Nat.mul_comm d.natDegree] using w) sr).1
  have L:2*(Fintype.card (SU wY (W77 c f U B-f.WF) (c.s-1) q (T-H) (c.J-4) d.natDegree h):ℤ) <=
      ag4 1048575 (W77 c f U B-f.WF) (c.s-1) q (T-H) (c.J-4) d.natDegree h 2:=by
    rw[uf2 _ _ _ _ _ _ _ _ hwY1]
    exact(ufl 1048575 (W77 c f U B-f.WF) (c.s-1) q (T-H) (c.J-4) d.natDegree h (by decide)
      (by simpa only[Nat.mul_comm d.natDegree] using M) cr).2
  have se:ag4 1048575 (W77 c f U B) c.s q T c.J d.natDegree h 1 =
      c.afL q h (W77 c f U B) d.natDegree:=by
    rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by clear*-S;omega),j.hufc]
    dsimp only[qZ.afL,T,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
    push_cast;ring
  have ce:ag4 1048575 (W77 c f U B-f.WF) (c.s-1) q (T-H) (c.J-4) d.natDegree h 2 =
      c.afK q H h (W77 c f U B) f.WF d.natDegree:=by
    rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by clear*-S;omega),j.hufa,
      Nat.cast_sub x,Nat.cast_sub hT]
    dsimp only[qZ.afK,T,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
    push_cast;ring
  have p:=jTi q H h hq wd height n _ _ _ _ _ _ _ _ _
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) W
  rw[<-o] at p
  have we:((regular f).card:ℤ)=2097152-(count f.k 0:ℤ)-(count f.k 1:ℤ)-(count f.k 3:ℤ)-(tM f:ℤ):=by
    clear*-part;omega
  have u (i:I):c.LU q T H (dep c f U i) (f.k i) =
      (Fintype.card (FC (dep c f U i) c.s q T):ℤ) -
       Fintype.card (FC (dep c f U i-f.k i) (c.s-1) q (T-H)):=by
    clear*-l height T hT
    have hd:=aZv c f U i
    have r1:q*(c.s+2*dep c f U i)<=T+1:=by
      have h1:c.s+2*dep c f U i<=c.aux1:=by clear*-hd l;omega
      have O:q*(c.s+2*dep c f U i)<=q*c.aux1:=Nat.mul_le_mul_left q h1
      rw[Nat.mul_comm q c.aux1] at O;clear*-O T height;omega
    have r2:q*((c.s-1)+2*(dep c f U i-f.k i))<=T-H+1:=by
      have h1:(c.s-1)+2*(dep c f U i-f.k i)+42<=c.aux1:=by clear*-hd l;omega
      have O:q*((c.s-1)+2*(dep c f U i-f.k i))+42*q<=q*c.aux1:=by
        calc q*((c.s-1)+2*(dep c f U i-f.k i))+42*q
            = q*((c.s-1)+2*(dep c f U i-f.k i)+42):=by ring
          _<=q*c.aux1:=Nat.mul_le_mul_left q h1
      rw[Nat.mul_comm q c.aux1] at O;clear*-O T height;omega
    have a:=TB (dep c f U i) c.s q T r1
    have b:=TB (dep c f U i-f.k i) (c.s-1) q (T-H) r2
    unfold qZ.LU;zify [hT] at a b;linarith only[a,b]
  have wi:c.LU q T H c.b 0=qZ.UC c.rkB0s c.lmB0s c.rkB0c c.lmB0c q (c.aux1*q) H:=by
    unfold qZ.LU qZ.UC;simp only[Nat.sub_zero,j.hrkB0s.1,j.hrkB0s.2,j.hrkB0c.1,j.hrkB0c.2,T];push_cast;ring
  have A:c.LU q T H c.b 1=qZ.UC c.rkB0s c.lmB0s c.rkB1c c.lmB1c q (c.aux1*q) H:=by
    unfold qZ.LU qZ.UC;simp only[j.hrkB0s.1,j.hrkB0s.2,j.hrkB1c.1,j.hrkB1c.2,T];push_cast;ring
  have Q:c.LU q T H (c.b+c.e) 2=qZ.UC c.rkE0s c.lmE0s c.rkE2c c.lmE2c q (c.aux1*q) H:=by
    unfold qZ.LU qZ.UC;simp only[j.hrkE0s.1,j.hrkE0s.2,j.hrkE2c.1,j.hrkE2c.2,T];push_cast;ring
  have R:c.LU q T H (c.b+c.r) 2=qZ.UC c.rkR0s c.lmR0s c.rkR2c c.lmR2c q (c.aux1*q) H:=by
    unfold qZ.LU qZ.UC;simp only[j.hrkR0s.1,j.hrkR0s.2,j.hrkR2c.1,j.hrkR2c.2,T];push_cast;ring
  have P:c.LU q T H (c.b+c.t) 3=qZ.UC c.rkT0s c.lmT0s c.rkT3c c.lmT3c q (c.aux1*q) H:=by
    unfold qZ.LU qZ.UC;simp only[j.hrkT0s.1,j.hrkT0s.2,j.hrkT3c.1,j.hrkT3c.2,T];push_cast;ring
  have D:c.LU q T H (c.b+750) 0=qZ.UC c.rkB0s c.lmB0s c.rkB0c c.lmB0c q (c.aux1*q) H+d0 c q T H:=by
    unfold qZ.LU d0 qZ.UC;simp only[(dLH c o).1,(dLH c o).2,(gla c o).1,(gla c o).2,T];push_cast;ring
  have E:c.LU q T H (c.b+750) 1-c.LU q T H c.b 1=d1 c q T H:=by
    rw[A];unfold qZ.LU d1 qZ.UC;simp only[(dLH c o).1,(dLH c o).2,(glb c o).1,(glb c o).2,T];push_cast;ring
  have m:ag4 1048575 (W77 c f U B-f.WF) (c.s-1) q (T-H) (c.J-4) d.natDegree h 2 +
      2*((∑ i,c.LU q T H (dep c f U i) (f.k i)) +
        ((regular f).card:ℤ)*((c.aPe:ℤ)*((T:ℤ)+c.s*H+1)-(if c.isTight then (c.ttB:ℤ)*q else 0)) +
        (tM f:ℤ)*(2*c.aec*((T:ℤ)+1)+c.aiZ*H))+bsv q b <
      ag4 1048575 (W77 c f U B) c.s q T c.J d.natDegree h 1:=by
    rw[se,ce,ugm c f T H U wg C,D,E,A,Q,R,P]
    unfold OT qZ.bca at p
    rw[<- G, <- we] at p
    have v:((f.WF:ℤ)-5242874)+5242874=(f.WF:ℤ):=by ring
    rw[v] at p
    dsimp only[T] at p ⊢
    push_cast at p ⊢
    linarith only[p]
  simp only[u] at m
  rw[Finset.sum_sub_distrib] at m
  refine⟨hT, ?_⟩
  linarith only[V,L,m]
private lemma aWv(wf:ℕ)(k:I->ℕ)(Az:Finset I):
    (wf:ℤ)-(wY-1:ℕ) - ∑ i∈Az,ucU.charge (k i)=G_val wf k Az:=by
  classical
  have a:(∑ i∈Az,ucU.charge (k i)) =
      (((Az.filter fun i=>k i=1).card+3*(Az.filter fun i=>k i=2).card +
        5*(Az.filter fun i=>3<=k i).card:ℕ):ℤ) -
      ((Az.filter fun i=>k i=0).card:ℤ):=by
    have b (i:I):ucU.charge (k i)=(if k i=1 then (1:ℤ) else 0) +
        (if k i=2 then 3 else 0)+(if 3<=k i then 5 else 0) -
        (if k i=0 then 1 else 0):=by
      unfold ucU.charge;split_ifs<;>omega
    simp only[b,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_ite,
      Finset.sum_const_zero,add_zero,sub_zero,Finset.sum_const,nsmul_eq_mul]
    push_cast;ring
  unfold G_val;rw[a];ring
private lemma ugs(c:qZ)(E:1<=c.b){l m:I->K}{q:ℕ}(f:Model l m q)
    (Az:Finset I)(d:A<=Az.card)(a:three f⊆Az):
    c.weight f < ∑ i:I,if i∈Az then 2*c.Ie f i else 2*c.abZ f i:=by
  classical
  have split (i:I):
      (if i∈Az then 2*c.Ie f i else 2*c.abZ f i) =
       (if i∈Az then 2*c.b else 0) +
       (if i∈regular f then 2*c.r else 0) +
       (if i∈three f then 2*c.t else 0) +
       (if i∈OL f then 2*c.e else 0):=by
    by_cases o:i∈Az
    · by_cases s:i∈regular f<;>by_cases D:i∈three f<;>by_cases p:i∈OL f<;>
       simp only[o,s,D,p,ite_true,ite_false,qZ.Ie]<;>ring
    · have H:i ∉ three f:=fun G=>o (a G)
      by_cases s:i∈regular f<;>by_cases p:i∈OL f<;>
       simp only[o,s,H,p,ite_true,ite_false,qZ.abZ]<;>ring
  have j (S:Finset I)(k:ℕ):(∑ i:I,if i∈S then k else 0)=S.card*k:=by
    rw[Finset.sum_ite_mem,Finset.univ_inter,Finset.sum_const,smul_eq_mul]
  simp only[split,Finset.sum_add_distrib,j]
  unfold qZ.weight;rw[aY5] at d ⊢
  have u:c.b*1476421<=c.b*Az.card:=Nat.mul_le_mul_left c.b d
  have h:1<=c.b*1476421:=Nat.mul_pos E aRx
  have v:Az.card*(2*c.b)=2*(c.b*Az.card):=by ring
  have x:(regular f).card*(2*c.r)=2*(c.r*(regular f).card):=by ring
  have y:(three f).card*(2*c.t)=2*(c.t*(three f).card):=by ring
  have w:(OL f).card*(2*c.e)=2*(c.e*(OL f).card):=by ring
  rw[v,x,y,w]
  exact(fun n g B C z (h1:n<=g)(h2:1<=n) =>
    (by omega:2*(n+B+C+z)-1 < 2*g+2*B+2*C+2*z))
    _ _ _ _ _ u h
private lemma aHh(b s k r t e l:ℕ)(c:k<=3)
  (a:UL (b+r+t+e) k s<=l+2*r):
  (2*(b:ℤ))+2*t+2*e+s*(2*(k:ℤ)-1)<=(l:ℤ):=by
 interval_cases k<;>simp[UL] at a ⊢<;>omega
lemma ccL(c:qZ){e g:I->K}{q:ℕ}(f:Model e g q)
    (Az U:Finset I)(d:A<=Az.card)(a:three f⊆Az)(l:U⊆Az)
    (B bonus:ℕ)(n:B<=1500*(Az.filter fun i=>f.k i=0).card+bonus)(o:1<=c.b):
    W77 c f U B < (∑ i:I,if i∈Az then 2*dep c f U i else 2*c.abZ f i)+bonus:=by
  classical
  have j (i:I):(if i∈Az then 2*dep c f U i else 2*c.abZ f i) =
    (if i∈Az then 2*c.Ie f i else 2*c.abZ f i) +
    (if i∈Az.filter (fun i=>f.k i=0) then 1500 else 0)+(if i∈U then 1500 else 0):=by
    by_cases h:i∈Az
    ·simp only[Finset.mem_filter,dep,h,true_and,ite_true];split_ifs<;>omega
    ·have p:i∉U:=fun m=>h (l m)
     simp[h,p]
  simp only[j,Finset.sum_add_distrib,Finset.sum_ite_mem,Finset.univ_inter,Finset.sum_const,smul_eq_mul]
  have:=ugs c o f Az d a
  unfold W77
  omega
private lemma jmy(c:qZ)(V:1<=c.b)
    (E:2*c.e*299639+c.s*86000+43687500<=c.pGap+1)
    {j l:I->K}{q:ℕ}{f:Model j l q}{Q:BiPoly (Polynomial K)}
    {Az:Finset I}(u: ∀ i,f.k i<=3)(p:three f⊆Az)(D:(OL f).card<=299639)
    (U:Finset I)(P:U⊆Az)(B:ℕ)(L:B<=1500*(Az.filter fun i=>f.k i=0).card+43687500)
    (F:tG Q wY+2*c.r*(regular f).card<=W77 c f U B+c.s*(f.WF-(wY-1)))
    (M: ∀ i,UL (dep c f U i) (f.k i) c.s <=
      Da Q (BinaryIRSProfile.domain i) (linePow j l q i)+(if i∈regular f then 2*c.r else 0))
    (O:G_val f.WF f.k Az < 86001):
    (tG Q wY:ℤ) -
     (∑ i∈Az,(Da Q (BinaryIRSProfile.domain i) (linePow j l q i):ℤ)) +
     2*(c.b:ℤ)*((Az.card:ℤ)-(A:ℤ))<=c.pGap:=by
  classical
  have N (i:I):
      (if f.k i=0 then (1500:ℤ) else 0)+(if i∈U then (1500:ℤ) else 0)+((2*(c.b:ℤ))+(if i∈three f then (2*(c.t:ℤ)) else 0) +
       (if i∈OL f then (2*(c.e:ℤ)) else 0)+(c.s:ℤ)*(2*(f.k i:ℤ)-1)) <=
      Da Q (BinaryIRSProfile.domain i) (linePow j l q i):=by
    have h:=aHh (c.b+(if f.k i=0 then 750 else 0)+(if i∈U then 750 else 0)) c.s (f.k i) (if i∈regular f then c.r else 0)
      (if i∈three f then c.t else 0) (if i∈OL f then c.e else 0)
      (Da Q (BinaryIRSProfile.domain i) (linePow j l q i)) (u i)
      (by
        have o:=M i
        unfold dep qZ.Ie at o
        rw[show (if i∈regular f then 2*c.r else 0)=2*(if i∈regular f then c.r else 0) by split<;>omega] at o
        have z (a b c d e f:ℕ):a+b+c+d+e+f=a+e+f+b+c+d:=by omega
        rw[z] at o
        exact o)
    simp only[Nat.cast_add,Nat.cast_ite,Nat.cast_ofNat,Nat.cast_zero,mul_ite,mul_zero] at h
    split_ifs at h ⊢<;>omega
  have m:=Finset.sum_le_sum (s:=Az) (fun i _=>N i)
  rw[Finset.sum_add_distrib,Finset.sum_add_distrib,<- Finset.sum_filter,<- Finset.sum_filter,
    Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr P,Finset.sum_const,Finset.sum_const,Finset.sum_add_distrib,
     Finset.sum_add_distrib,Finset.sum_add_distrib,
    <- Finset.sum_filter, <- Finset.sum_filter,
    Finset.filter_mem_eq_inter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr p,
    Finset.sum_const,Finset.sum_const,Finset.sum_const, <- Finset.mul_sum] at m
  simp only[nsmul_eq_mul] at m
  have S:G_val f.WF f.k Az=(f.WF:ℤ)-(wY-1:ℕ) - ∑ i∈Az,ucU.charge (f.k i):=
    (aWv f.WF f.k Az).symm
  have y:(∑ i∈Az,ucU.charge (f.k i)) = ∑ i∈Az,(2*(f.k i:ℤ)-1):=by
    apply Finset.sum_congr rfl;intro i _;unfold ucU.charge;rw[min_eq_left (u i)]
  rw[y,bgT] at S
  have W:(tG Q wY:ℤ)+2*(c.r:ℤ)*((regular f).card:ℤ) <=
      2*((c.b:ℤ)*1476421+c.r*((regular f).card:ℤ)+c.t*((three f).card:ℤ) +
        c.e*((OL f).card:ℤ))-1+1500*(U.card:ℤ)+B+c.s*((f.WF:ℤ)-1048574):=by
    have h:=Int.ofNat_le.mpr F;unfold W77 at h;have J:=f.lower;rw[bgT] at h J
    have G:1<=2*(c.b*1476421+c.r*(regular f).card+c.t*(three f).card+c.e*(OL f).card):=
      Nat.le_trans (Nat.mul_pos V aRx) (Nat.le_trans (Nat.le_add_right _ _)
        (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _)
          (Nat.le_mul_of_pos_left _ (by decide)))))
    have T:(c.weight f:ℤ)=2*((c.b:ℤ)*1476421+c.r*((regular f).card:ℤ) +
        c.t*((three f).card:ℤ)+c.e*((OL f).card:ℤ))-1:=by
      unfold qZ.weight;rw[aY5,Nat.cast_sub G];push_cast;ring
    push_cast [Nat.cast_sub J] at h;linarith only[h,T]
  have R:(f.WF:ℤ)-1048574-(∑ i∈Az,(2*(f.k i:ℤ)-1))<=86000:=by omega
  have H:(c.s:ℤ)*((f.WF:ℤ)-1048574-(∑ i∈Az,(2*(f.k i:ℤ)-1)))<=(c.s:ℤ)*86000:=
    mul_le_mul_of_nonneg_left R (Nat.cast_nonneg c.s)
  have C:2*(c.e:ℤ)*((OL f).card:ℤ)<=2*(c.e:ℤ)*299639:=
    mul_le_mul_of_nonneg_left (by exact_mod_cast D) (by positivity)
  have g:(0:ℤ)<=((Az∩OL f).card:ℤ)*(2*(c.e:ℤ)):=by positivity
  have v:2*(c.e:ℤ)*299639+(c.s:ℤ)*86000+43687500-1<=(c.pGap:ℤ):=by
    have:=Int.ofNat_le.mpr E;push_cast at this;linarith
  have w:(Az.card:ℤ)*(2*(c.b:ℤ))=2*(c.b:ℤ)*(Az.card:ℤ):=by ring
  have x:((three f).card:ℤ)*(2*(c.t:ℤ))=2*(c.t:ℤ)*((three f).card:ℤ):=by ring
  rw[aY5];push_cast at m R H C g ⊢
  have n:=Int.ofNat_le.mpr L;push_cast at n
  linarith only[n,W,m,H,C,g,v,w,x]
lemma iMN{c:qZ}(cg:c=g)(o:Cert c){d e:I->K}{q:ℕ}(hq:q=1\/q=2)
    (f:Model d e q)(h:Xo f)(C: ∀ i,f.k i<=3)(hi:f.WF<=5625471)
    (S:Finset K)(P:K->K[X])(Az:K->Finset I)
    (m: ∀ z∈S,Nonempty (Hz f z (P z) (Az z)))
    (wg: ∀ z∈S,G_val f.WF f.k (Az z) < 86001)
    (U:Finset I)(B:ℕ)(bonus:K->ℕ)
    (wd:∀z∈S,U⊆Az z)(cap:∀z∈S,bonus z<=43687500)
    (G:∀z∈S,B<=1500*((Az z).filter fun i=>f.k i=0).card+bonus z)
    (T:1500*U.card+B<=1500*122083+43687500)
    (Q:BiPoly (Polynomial K))(E:Finset K)
    (x:Q≠0)(wb:Q.natDegree<=c.J+4*c.s)
    (ec:E.card<=Fintype.card (Fin (regular f).card)*mixed q f.F)
    (sc: ∀ j a,((Q.coeff j).coeff a).natDegree<=c.aux1*q+c.s*mixed q f.F)
    (wt:tG Q wY+2*c.r*(regular f).card<=W77 c f U B+c.s*(f.WF-(wY-1)))
    (wa: ∀ i,UL (dep c f U i) (f.k i) c.s <=
      Da Q (BinaryIRSProfile.domain i) (linePow d e q i)+(if i∈regular f then 2*c.r else 0))
    (O: ∀ z ∉ E,z∈S -> ∀ (fits:Finset I),(P z).natDegree<=wY->evalContact (ubu f.F z) (P z)=0 ->
      (∀ i,i∈fits↔(P z).eval (BinaryIRSProfile.domain i)=(linePow d e q i).eval z) ->
      W77 c f U B < (∑ i,if i∈fits then 2*dep c f U i else 2*c.abZ f i)+bonus z ->
      BCHKSSubstitutionVanish.triEval Q z (P z)=0):
    PC d e q S P Az (c.pBud1*q+2097152*(42*q)):=by
  classical
  have W:=of_decide_eq_true o.hok
  have hb:1<=c.b:=W.1
  have w:c.aux1+c.s*42<=c.pSeed1:=W.2.2.2.2.2.2.2.2.2.2.2.1
  have H:c.J+4*c.s<=c.pDeg:=W.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have wj:=W.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have wi:=W.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have height:mixed q f.F<=42*q:=h.height
  have R:(OL f).card<=299639:=by
    have hc:=h.charge;unfold uc1.charge at hc;rw[ue9]
    clear*-hc;omega
  obtain⟨_,h3⟩ := ugn f C
  have L:(regular f).card<=2097152:=by
    have:=Finset.card_le_univ (regular f);rw[ahk.ahW] at this;exact this
  rw[Fintype.card_fin] at ec
  have we:E.card<=2097152*(42*q):=ec.trans (Nat.mul_le_mul L height)
  have N: ∀ j a,((Q.coeff j).coeff a).natDegree<=c.pSeed1*q:=fun j a=>by
    have h1:=sc j a
    have h2:c.s*mixed q f.F<=c.s*(42*q):=Nat.mul_le_mul_left c.s height
    have wk:(c.aux1+c.s*42)*q<=c.pSeed1*q:=Nat.mul_le_mul_right q w
    have h4:c.aux1*q+c.s*(42*q)=(c.aux1+c.s*42)*q:=by ring
    omega
  have l:(OL f).card+3*(three f).card<=299639:=by
    rw[ue9,h3]
    have he:count f.k 3=(uc1.forced f).card:=by unfold count uc1.forced;rfl
    rw[he];have ch:=h.charge;unfold uc1.charge at ch;omega
  have qw:tG Q wY<=c.pWt:=by
    clear*-cg hi T l wt
    subst c
    change tG Q wY+2*831*(regular f).card<=2*(4234*1476421+831*(regular f).card+1212*(three f).card+404*(OL f).card)-1+1500*U.card+B+1662*(f.WF-1048574) at wt
    change tG Q wY<=20661003182
    have sf:f.WF-1048574<=4576897:=by omega
    have bf:=Nat.sub_le (2*(4234*1476421+831*(regular f).card+1212*(three f).card+404*(OL f).card)) 1
    linarith only[sf,T,l,wt,bf]
  have forced (z:K)(n:z∈S):three f⊆Az z:=by
    obtain⟨dz⟩ := m z n;intro i wh
    rw[<- dz.fitSet];apply dz.forcedFits i;rw[dz.orders];exact a5u f wh
  have M: ∀ z∈S \ E,BCHKSSubstitutionVanish.triEval Q z (P z)=0:=by
    intro z n;have v:=(Finset.mem_sdiff.mp n).1;obtain⟨dz⟩ := m z v
    have pd:(P z).natDegree<=wY:=dz.message ▸ dz.D.hPdeg
    have wc:evalContact (ubu f.F z) (P z)=0:=by
      rw[<- dz.message, <- dz.aed];unfold lY.kA.F;exact dz.D.hFvan
    have wf (i:I):i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=(linePow d e q i).eval z:=by
      rw[ubx.udz, <- dz.fitSet,dz.fullFits,dz.message,dz.received]
    have V:A<=(Az z).card:=dz.fitSet ▸ dz.D.hAz_card
    exact O z (Finset.mem_sdiff.mp n).2 v (Az z) pd wc wf (ccL c f (Az z) U V (forced z v) (wd z v) B _ (G z v) hb)
  have t (z:K)(n:z∈S \ E):
      (tG Q wY:ℤ)-(∑ i∈Az z,(Da Q (BinaryIRSProfile.domain i) (linePow d e q i):ℤ)) +
      2*(c.b:ℤ)*((Az z).card-(A:ℤ))<=c.pGap:=
    jmy c hb (by rw[cg];decide+kernel) C (forced z (Finset.mem_sdiff.mp n).1) R U (wd z (Finset.mem_sdiff.mp n).1) B
      ((G z (Finset.mem_sdiff.mp n).1).trans (Nat.add_le_add_left (cap z (Finset.mem_sdiff.mp n).1) _)) wt wa (wg z (Finset.mem_sdiff.mp n).1)
  have u:uhe.ail c.b c.pDeg c.pWt c.pGap q (c.pSeed1*q) (c.pBud1*q) (c.pw q)=true:=by
    rcases hq with rfl | rfl
    ·exact o.hallow1
    ·exact o.hallow2
  let p:=c.pBud1*q
  have y:adN d e q (S \ E) P Az p:=
    adN.lineOrder Q c.b c.pDeg (c.pSeed1*q) c.pWt c.pGap
      (c.pw q) u x (wb.trans H) N qw M t
  refine⟨E,1,fun _=>S \ E,fun _=>p,fun _=>Finset.sdiff_subset, ?_,fun _=>y, ?_⟩
  · intro z n
    by_cases zz:z∈E
    ·exact Finset.mem_union_left _ zz
    ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨n,zz⟩⟩)
  ·rw[Fin.sum_univ_one,Nat.add_comm];exact Nat.add_le_add_left we p
open ctB DC
lemma i9u{c:qZ}(cg:c=g)(n:Cert c)(o:c.isTight=true)(O:c.excStep=2)
    {l m:I->K}{q:ℕ}(hq:q=1\/q=2)
    (f:Model l m q)(p:Xo f)
    (D: ∀ i,f.k i<=3)(hi:f.WF<=5625471)(_n3:(three f).card<=99880)
    (d:K[X][X])(A:IsReduced ((f.F.coeff 1).coeff 4) d)
    (S:Finset K)(P:K->K[X])(Az:K->Finset I)
    (y: ∀ z∈S,Nonempty (Hz f z (P z) (Az z)))
    (wd: ∀ z∈S,G_val f.WF f.k (Az z) < 86001)
    (U:Finset I)(wb:∀i∈U,f.k i=1)(B b:ℕ)(bonus:K->ℕ)
    (wi:∀z∈S,U⊆Az z)(cap:∀z∈S,bonus z<=43687500)
    (W:∀z∈S,B<=1500*((Az z).filter fun i=>f.k i=0).card+bonus z)
    (wf:1500*U.card+B<=1500*122083+43687500)
    (V:1048575*(c.J+c.s)+c.s*d.natDegree<=W77 c f U B)
    (R:1048575*((c.J-4)+(c.s-1))+(c.s-1)*d.natDegree<=W77 c f U B-f.WF)
    (M:Type) [Fintype M](G:(2:ℤ)*Fintype.card M<=bsv q b)
    (t:K[X])(w:Finset I)(x:∀i∈w,14262<=UL (dep c f U i) (f.k i) c.s)
    (wg:azj M f.F BinaryIRSProfile.domain (linePow l m q) w S P t c.s (c.J+4*c.s) wY
     (W77 c f U B+c.s*(f.WF-(wY-1))) (c.aux1*q+c.s*mixed q f.F) 14262 bonus)
    (wc:aZM ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (tM f) d.natDegree B U.card b):
    PC l m q S P Az (c.pBud1*q+2097152*(42*q)):=by
  classical
  have ok:=of_decide_eq_true n.hok
  have we:1<=c.s:=by omega
  have C:2<=c.J+c.s:=by omega
  let H:=mixed q f.F;let h:=TS d;let T:=c.aux1*q
  obtain⟨hT,hbud⟩ := iYG cg n hq f p D (hi.trans (by decide)) d A U wb B b V R wc
  simp only[o, ↓reduceIte] at hbud
  have rr:=cRR n o q H
  have td:=(ejX c O C (OL f).card T H hT).trans_eq (by rw[ud4])
  have v:
      (∑ i,Fintype.card (FC (dep c f U i) c.s q T)) +
       (regular f).card*Fintype.card (DG.aap (c.b+c.r) c.s c.r c.J q (T+c.s*H)) +
       Fintype.card (ud2 (Fin (OL f).card) c.s (c.J+c.s) T H (fun _=>c.e))+Fintype.card M +
       Fintype.card (SU wY (W77 c f U B-f.WF) (c.s-1) q (T-H) (c.J-4) d.natDegree h) <
      Fintype.card (SU wY (W77 c f U B) c.s q T c.J d.natDegree h) +
       (∑ i,Fintype.card (FC (dep c f U i-f.k i) (c.s-1) q (T-H))) +
       Fintype.card (ud7 (Fin (OL f).card) c.s (c.J+c.s) T H (fun _=>c.e) (fun _=>2)):=by
    apply Int.ofNat_lt.mp;push_cast;rw[rr];dsimp only[T,H,h] at hbud td ⊢;push_cast at hbud td ⊢;linarith only[hbud,td,G]
  obtain⟨r,rmem,ronto⟩ := uex (regular f)
  obtain⟨e,emem,eonto⟩ := uex (OL f)
  choose L Ln Lb Lf using fun i=>b0n c f le_rfl (e i) (emem i)
  have a (j:Fin (regular f).card):=ueH c f (r j) (rmem j)
  have wh (j:Fin (regular f).card):dep c f U (r j)=c.b+c.r:=by
    have eq:=(a j).1
    have no:r j∉U:=fun jU=>by have:=wb _ jU;omega
    simp[dep,(a j).2.2.1,eq,no]
  have u:
      (∑ i,Fintype.card (FC (dep c f U i) c.s q T)) +
       (∑ j,Fintype.card (DG.aap (dep c f U (r j)) c.s c.r c.J q (T+c.s*H))) +
       Fintype.card (ud2 (Fin (OL f).card) c.s (c.J+c.s) T H (fun _=>c.e))+Fintype.card M +
       Fintype.card (SU wY (W77 c f U B-wdeg wY f.F) (c.s-1) q (T-mixed q f.F) (c.J-4) d.natDegree h) <
      Fintype.card (SU wY (W77 c f U B) c.s q T c.J d.natDegree h) +
       (∑ i,Fintype.card (FC (dep c f U i-f.k i) (c.s-1) q (T-H))) +
       Fintype.card (ud7 (Fin (OL f).card) c.s (c.J+c.s) T H (fun _=>c.e) (fun _=>2)):=by
    have tc:=cR1 (fun j=>dep c f U (r j)) c.s c.r c.J q (T+c.s*H) wh
    have gc:=ugk (congrArg (W77 c f U B - ·) f.fw) wY (c.s-1) q (T-H) (c.J-4) d.natDegree h
    rw[tc,gc];exact v
  have N (i:I)(hi':i∈regular f): ∃ j,r j=i/\c.r=c.r:=by
    obtain⟨j,hj⟩ := ronto i hi';exact⟨j,hj,rfl⟩
  have wa (i:I)(non:c.abZ f i≠0):
      (∃ j,r j=i/\c.r=c.abZ f i)\/(∃ j,e j=i/\c.e=c.abZ f i):=by
    by_cases hr:i∈regular f
    ·obtain⟨j,hj⟩ := ronto i hr;exact Or.inl ⟨j,hj,(ueH c f i hr).2.2.2.symm⟩
    by_cases he:i∈OL f
    ·obtain⟨j,hj⟩ := eonto i he;exact Or.inr ⟨j,hj,(ax4 c f i he).2.2.symm⟩
    ·simp[qZ.abZ,hr,he] at non
  have cd:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d A).1
  obtain⟨Q,E,proper,qcap,ec,sc,wt,ordQ,capQ⟩ := ikU
    (J:=c.J) (JB:=c.J+c.s) (by decide:1 < wY) we hT (Or.inr le_rfl)
    BinaryIRSProfile.domain (linePow l m q) r e (regular f) c.r f.k (dep c f U) (c.abZ f)
    (fun _=>c.r) c.e N wa f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant
    f.fw.le f.lower f.quartic f.ord f.degree f.lifted f.exactOrd (ubx.ugF l m q)
    d A.1 A.2.1 cd (fun j=>(a j).1) (fun j=>(a j).2.1)
    L (fun _=>2) (fun _=>C) Ln Lb Lf (fun j=>(ax4 c f (e j) (emem j)).2.1) S P t w x wg u
  exact iMN cg n hq f p D hi S P Az y wd U B bonus wi cap W wf Q E proper qcap ec sc wt ordQ capQ
end ProximityPrize.SubmissionBinaryLower.cr7
namespace ProximityPrize.SubmissionBinaryLower.DC
open Polynomial ubi ubw ucq
open ucK uck ucz DG
open ufW Fa
open scoped BigOperators Classical
section
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open MX LA KW Fe.Gl
namespace cbz
section
lemma iPx(a:ℕ)(u:a<=821) [Fintype K]{ι:Type}{q d:ℕ}(g:Graph K q d)
  (w W j h:ℕ)(B:K->ℕ)(A:K[X])(x:ι↪K)(y:ι->K[X])(U:Finset ι)(yd:∀i,(y i).natDegree<=q)
  (H:36<=d)(D:d<=11650)(o:A≠0)(s:A.natDegree<=382597)
  (r:100000000000<=g.S.card)(e:1000000000000000<=Fintype.card K)
  (c:1975069<=U.card)(b:U.card<=2097152)(L:W<=23842000000)
  (E:w=1048575)(G:j=19221)(C:h=14262)
  (F:ContactPoly (Polynomial K))(P:K->K[X])(t:K[X])
  (l:F.natDegree<=1)(f:contactDeriv F=0)
  (p:g.aZz A F x P t a B)
  (top:ℕ)(J:top<=337209975*q):
  azj (rows 1662 a 19221 q (height (d+11))) F x y U g.S P t 1662 j w W top h B:=by
 subst j w h
 refine g.bH2 337292195 1662 a 19221 1048575 W top 14262 B A (height (d+11)) x y U yd
  ?_ o ?_ ?_ (by omega) ?_ F P t l f (by decide) (by omega) p
 ·omega
 ·intro k m
  have v:=Nat.mul_le_mul (show 14262-k<=14262 by omega) b
  unfold height
  omega
 ·have:=Nat.mul_le_mul_right d r
  omega
 intro k m
 have n:=Nat.mul_le_mul_left (14262-k) c
 have z:1048575*k<=23842000000:=by omega
 rw[mul_comm _ 1975069] at n
 unfold height
 omega
end
end cbz
end
end
end ProximityPrize.SubmissionBinaryLower.DC
namespace ProximityPrize.SubmissionBinaryLower.cr7
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY jF)
open ubi ubw ucq ucZ
open ucK uck ucz LA Sc Sf
open ucb LG BE sY
open MX lY Og
open KW (TB MY qJ)
open BE (jS)
open udj (regular three)
open ueK (exceptional)
open ucg (count ueQ)
open ubx (A linePow)
open udD (G_val)
open Ef (tM HV)
open Fa (GU Da)
open Fe.Gl (tG)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
open sN
open DC
lemma i85{b c:I->K}{q:ℕ}(f:Model b c q)(a:∀i,f.k i<=3)(U:Finset I)
  (o:count f.k 0+count f.k 1+count f.k 3<=122083):
  ∃V:Finset I,1975069<=V.card/\V.card<=2097152/\∀i∈V,14262<=UL (dep g f U i) (f.k i) g.s:=by
 classical
 refine⟨Finset.univ.filter (fun i=>2<=f.k i),?_,?_,?_⟩
 ·have h:=ucg.aUN (Finset.univ:Finset I) f.k a (fun _=>1)
  simp only[Finset.sum_const,nsmul_eq_mul,Finset.card_univ,ahk.ahW,mul_one] at h
  change 2097152=count f.k 0+count f.k 1+count f.k 2+count f.k 3 at h
  suffices count f.k 2<=(Finset.univ.filter (fun i=>2<=f.k i)).card by omega
  exact Finset.card_le_card fun i d=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp d).2.ge⟩
 ·change _<=ubl.N;rw[<-ahk.ahW]
  exact Finset.card_le_univ _
 ·intro i d
  have p:2<=f.k i:=(Finset.mem_filter.mp d).2
  have n:=a i
  have h:4638<=g.Ie f i:=by
    change 4638<=4234+(if i∈regular f then 831 else 0)+(if i∈three f then 1212 else 0)+(if i∈OL f then 404 else 0)
    rcases(show f.k i=2\/f.k i=3 by omega) with r|r
    ·by_cases m:exceptional f i
     ·have e:i∈OL f:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,r,m⟩
      rw[if_pos e];omega
     ·have l:i∈regular f:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,r,m⟩
      rw[if_pos l];omega
    ·have j:i∈three f:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,r⟩
     rw[if_pos j];omega
  change 14262<=UL (dep g f U i) (f.k i) 1662
  unfold dep UL
  interval_cases f.k i<;>norm_num<;>omega
open DC
lemma iY8(n m v r e j B wf:ℕ)
  (d:e+3*v<=299639)(c:1500*j+B<=1500*(n+m)+43687500)
  (a:n+m+v+r+e=2097152)(b:n+m+v<=122083)(f:wf<=5625471):
  let W:=2*(4234*1476421+831*r+1212*v+404*e)-1+1500*j+B
  15731907945<=W+1662*(n+m)/\W+1662*(wf-1048574)<=23842000000:=by
 dsimp
 omega
lemma iYT(w d f n m:ℕ)(dt:d+5242874<=f)
  (b:15731907945<=w+1662*(n+m))(a:f+n+m<=5625471):
 1048575*(12573+1662)+1662*d<=w/\1048575*((12573-4)+(1662-1))+(1662-1)*d<=w-f:=by omega
lemma jR5{l m:I->K}{q b:ℕ}(hq:q=1\/q=2)
    (f:Model l m q)(u:Xo f)(j:∀i,f.k i<=3)(W:f.WF<=5625471)
    (d:K[X][X])(A:IsReduced ((f.F.coeff 1).coeff 4) d)(dt:d.natDegree<=382597)
    (S:Finset K)(P:K->K[X])(Az:K->Finset I)
    (n:∀z∈S,Nonempty (Hz f z (P z) (Az z)))
    (D:∀z∈S,G_val f.WF f.k (Az z) < 86001)
    (U:Finset I)(M:∀i∈U,f.k i=1)(B:ℕ)(bonus:K->ℕ)
    (O:∀z∈S,U⊆Az z)(cap:∀z∈S,bonus z<=43687500)
    (x:∀z∈S,B<=1500*((Az z).filter fun i=>f.k i=0).card+bonus z)
    (H:1500*U.card+B<=1500*(count f.k 0+count f.k 1)+43687500)
    (s:count f.k 0+count f.k 1+count f.k 3<=122083)
    (a:f.WF+count f.k 0+count f.k 1<=5625471)
    (sz:100000000000<=S.card)(t:K[X])(v:36<=b)(G:b<=11650)
    (p:Graph K q b)(R:p.S=S)(L:K[X])(nz:L≠0)(ad:L.natDegree<=382597)
    (pa:p.aZz L f.F BinaryIRSProfile.domain P t 821 bonus)
    (y:aZM ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (tM f) d.natDegree B U.card b):
    PC l m q S P Az (4580000000000000000*q):=by
  have Q:(OL f).card+3*(three f).card<=299639:=by
    rw[ue9]
    have e:=u.charge;unfold uc1.charge at e
    change (uc1.exceptions f).card+3*(uc1.forced f).card<=299639
    clear*-e;omega
  obtain⟨part,th⟩:=ugn f j
  rw[<- ud4,<-th] at part
  rw[<-th] at s
  have o:=s;rw[th] at o
  have wt:15731907945<=W77 g f U B+1662*(count f.k 0+count f.k 1)/\W77 g f U B+1662*(f.WF-1048574)<=23842000000:=
    iY8 _ _ _ _ _ _ _ _ Q H part s W
  have c:d.natDegree+5242874<=f.WF:=by
    have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d A).2.1
    rw[f.fw] at w
    rw[Nat.add_assoc] at w
    exact w
  obtain⟨roomS,roomC⟩:=iYT _ _ _ _ _ c wt.1 a
  obtain⟨V,vl,vh,vo⟩:=i85 f j U o
  have r:(2:ℤ)*Fintype.card (cbz.utV q (b+11))<=bsv q b:=by
    unfold bsv
    have h:=cbz.u8F q (b+11) (v.trans (Nat.le_add_right _ _))
    push_cast at h
    exact h
  have J:azj (cbz.utV q (b+11)) f.F BinaryIRSProfile.domain (linePow l m q) V S P t
    1662 19221 wY (W77 g f U B+1662*(f.WF-1048574)) (337140171*q+1662*mixed q f.F) 14262 bonus:=by
    rw[<-R]
    exact cbz.iPx 821 le_rfl p wY _ 19221 14262 bonus L _ _ V (ubx.ugF _ _ _) v G nz ad
      (R.symm ▸ sz) (by rw[BF64.card_ext3];decide) vl vh wt.2 rfl rfl rfl f.F P t f.slope.le f.invariant pa _
      (by have:=u.height;clear*-this;omega)
  obtain⟨E,N,T,C,ss,cv,pr,total⟩:=i9u rfl jmu rfl rfl hq f u j (W.trans (by decide))
    (by clear*-Q;omega) d A S P Az n D U M B b bonus O cap x (by omega) roomS roomC _
    r t V vo J y
  refine⟨E,N,T,C,ss,cv,pr,total.trans ?_⟩
  change 4579999999900000000*q+2097152*(42*q)<=4580000000000000000*q
  clear*-hq;omega
