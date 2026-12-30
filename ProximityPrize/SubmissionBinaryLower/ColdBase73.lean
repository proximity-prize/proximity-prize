import ProximityPrize.SubmissionBinaryLower.BlockInfGain51
import ProximityPrize.SubmissionBinaryLower.GainShape68
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ueX
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY N)
open ubi ubw ucq ucZ
open udD (VJ)
open ucK uck ucz udC ueS
open udH uda udR
open ucF (MG)
open udj (regular three interpolate)
open ucg (count)
open ubx (Tg udz)
open udo (AQc)
open ucV (yN YJ)
open ucT.Weighted (Vi)
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
attribute [local irreducible] Qc Sv
open uht
namespace udl.Exc73
section
noncomputable def uhu {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q):Finset I:=
 Finset.univ.filter fun i=>f.k i=2/\i ∉ regular f
def A48:ℕ:=1476660
noncomputable def ufJ {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q) (U:Finset I) (L:ℕ):ℕ:=
 9138*A48+392*(regular f).card+392*(uhu f).card+6262*L+2200*(three f).card+10384*(U).card-1
noncomputable def jQ {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q) (U:Finset I) (i:I):ℕ:=
 if f.k i=0 then 0
 else if f.k i=1 then (if i∈U then 0 else 4569)
 else if f.k i=2 then 4765
 else 5669
noncomputable def ufg {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q) (i:I):ℕ:=
 if i∈regular f then 196 else if i∈uhu f then 196 else 0
def uc6 (q T H m k:ℕ):ℤ:=
 (Qc m 2200:ℤ)*(T+1)-q*Sv m 2200 -
  ((Qc (m-k) 2199:ℤ)*((T:ℤ)-H+1)-q*Sv (m-k) 2199)
def uhE (q T H:ℕ) (n₀ LG Lc ABk nX M:ℕ):ℤ:=
 (n₀:ℤ)*uc6 q T H 0 0+
 (LG:ℤ)*uc6 q T H 4569 1+
 (nX:ℤ)*uc6 q T H 4765 2+
 (ABk:ℤ)*uc6 q T H 4765 2+
 (Lc:ℤ)*uc6 q T H 5669 3+
 (M:ℤ)*(uc6 q T H 0 1-uc6 q T H 4569 1)
theorem un7 {Kc Kl:I->K} {q:ℕ}
  (f:Model Kc Kl q) (U:Finset I) (u1:∀i∈U,f.k i=1) (T H:ℕ) (US:∀ i,f.k i<=3):
  let AVE:=Finset.univ.filter fun i:I=>f.k i=2/\i ∉ regular f
  (∑ i:I,uc6 q T H (jQ f U i) (f.k i))=
   uhE q T H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card AVE.card (U).card:=by
 dsimp only
 let s0:=Finset.univ.filter fun i:I=>f.k i=0
 let s1:=Finset.univ.filter fun i:I=>f.k i=1
 let s2e:=Finset.univ.filter fun i:I=>f.k i=2/\i ∉ regular f
 let s2r:=regular f
 let s3:=Finset.univ.filter fun i:I=>f.k i=3
 have AoV:∀ i:I,
   uc6 q T H (jQ f U i) (f.k i)=
   (if i∈s0 then uc6 q T H 0 0 else 0)+
   (if i∈s1 then uc6 q T H 4569 1 else 0)+
   (if i∈s2e then uc6 q T H 4765 2 else 0)+
   (if i∈s2r then uc6 q T H 4765 2 else 0)+
   (if i∈s3 then uc6 q T H 5669 3 else 0)+
   (if i∈U then uc6 q T H 0 1-uc6 q T H 4569 1 else 0):=by
  intro i
  have hk:=US i
  have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=>h (Finset.mem_filter.mp hr).2.1
  by_cases hj:i∈U
  .have hki:=u1 i hj
   have nr:=notreg (by omega)
   simp[s0,s1,s2e,s2r,s3,hki,nr,jQ,hj]
  interval_cases hki:f.k i
  .have nr:=notreg (by decide);simp[s0,s1,s2e,s2r,s3,hki,nr,jQ,hj]
  .have nr:=notreg (by decide);simp[s0,s1,s2e,s2r,s3,hki,nr,jQ,hj]
  .by_cases hr:i∈regular f<;>simp[s0,s1,s2e,s2r,s3,hki,hr,jQ,hj]
  .have nr:=notreg (by decide);simp[s0,s1,s2e,s2r,s3,hki,nr,jQ,hj]
 simp only[AoV,Finset.sum_add_distrib,<-Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
 rfl
end
section
theorem un6 {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q)
  (U:Finset I) (u1:∀i∈U,f.k i=1) (US:∀ i,f.k i<=3) (ACs:5242874<=f.WF) (ALl:f.WF<=5618604)
  (L:ℕ) (Az:Finset I) (low:L<=(Az.filter fun i=>f.k i=0).card) (many:A48<=Az.card) (ACC:three f ⊆ Az) (joint:U ⊆ Az)
  :
  ufJ f U L<∑ i:I,if i∈Az then 2*ub7.A6W (f.k i) (jQ f U i) 7700 (9761) (i∈U) else 2*ufg f i:=by
 have A4x (i:I):
   ((if i∈Az then 2*ub7.A6W (f.k i) (jQ f U i) 7700 (9761) (i∈U) else 2*ufg f i:ℕ):ℤ)=
    (if i∈regular f then (392:ℤ) else 0)+
    (if i∈uhu f then (392:ℤ) else 0)+
    (if i∈three f then (2200:ℤ) else 0)+
    (if i∈Az then (9138:ℤ)+(if f.k i=0 then 6262 else 0) else 0)+
    (if i∈U then (10384:ℤ) else 0):=by
  have hk:=US i
  have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=>h (Finset.mem_filter.mp hr).2.1
  by_cases hj:i∈U
  .have hki:=u1 i hj
   have nr:=notreg (by omega)
   have hA:=joint hj
   simp[hA,nr,three,hki,uhu,jQ,ub7.A6W,hj]
  by_cases hA:i∈Az
  .interval_cases hki:f.k i
   .have nr:=notreg (by decide);simp[hA,nr,three,hki,uhu,jQ,ub7.A6W,hj]
   .have nr:=notreg (by decide);simp[hA,nr,three,hki,uhu,jQ,ub7.A6W,hj]
   .by_cases hr:i∈regular f<;>simp[hA,hr,three,hki,uhu,jQ,ub7.A6W,hj]
   .have nr:=notreg (by decide);simp[hA,nr,three,hki,uhu,jQ,ub7.A6W,hj]
  .have n3:i ∉ three f:=fun h3=>hA (ACC h3)
   by_cases hr:i∈regular f<;>simp[hA,hr,n3,ufg,uhu,hj]<;>split_ifs<;>simp
 have ACa:((∑ i:I,if i∈Az then 2*ub7.A6W (f.k i) (jQ f U i) 7700 (9761) (i∈U) else 2*ufg f i:ℕ):ℤ)=
   392*((regular f).card:ℤ)+392*((uhu f).card:ℤ)+2200*((three f).card:ℤ)+9138*(Az.card:ℤ)+
   6262*((Az.filter fun i=>f.k i=0).card:ℤ)+10384*((U).card:ℤ):=by
  rw[Nat.cast_sum]
  simp only[A4x,Finset.sum_add_distrib,<-Finset.sum_filter,
   Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
  ring
 apply Int.ofNat_lt.mp
 rw[ACa]
 unfold ufJ A48 at*
 omega
def uj2 (Kc Kl:I->K) (q:ℕ) (S:Finset K) (P:K->K[X]) (Az:K->Finset I):Prop:=
 ∃ (Q:Nd (Polynomial K)) (E:Finset K),Q≠0/\Q.natDegree<=22337/\
  E.card<=2097152*(42*q)/\
  (∀ j a,((Q.coeff j).coeff a).natDegree<=260092400*q)/\
  Vi Q wY<=24500000000/\
  (∀ z∈S,z ∉ E->BCHKSSubstitutionVanish.triEval Q z (P z)=0)/\
  (∀ z∈S,(Vi Q wY:ℤ) -
   (∑ i∈Az z,(YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i):ℤ))+
   2*(4569:ℤ)*((Az z).card-(A48:ℤ))<=390000000)
def FDi (q:ℕ):AQc:=
 ⟨true,1421,9116270974,172,99,427986,15307121882,(if q=1 then 24421295704 else 41190125773),0,0⟩
open ucb
theorem EaW {Kc Kl:I->K} {q:ℕ} (hq:q=1\/q=2)
  {S:Finset K} {P:K->K[X]} {Az:K->Finset I}
  (RA:uj2 Kc Kl q S P Az):
  AFe Kc Kl q S P Az (4580000000000000000*q):=by
 obtain ⟨Q,E,qn,qd,ZJ,ht,wt,van,AsM⟩:=RA
 have AOE:AaN Kc Kl q (S \ E) P Az (4579999999900000000*q):=
  AaN.lineOrder Q 4569 22337 (260092400*q) 24500000000 390000000
   (FDi q) (by rcases hq with rfl|rfl<;>decide+kernel) qn qd ht wt
   (fun z hz=>van z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
   (fun z hz=>by
    have h:=AsM z (Finset.mem_sdiff.mp hz).1
    have ha:A48<=ubx.A:=by decide
    omega)
 refine ⟨E,1,fun _=>S \ E,fun _=>4579999999900000000*q,fun _=>Finset.sdiff_subset,?_,fun _=>AOE,?_⟩
 .intro z hz
  by_cases he:z∈E
  .exact Finset.mem_union_left _ he
  .exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,he⟩⟩)
 .rw[Fin.sum_univ_one];omega
end
section
def AsB (q H n₀ M dt:ℕ):ℤ:=
 let T:=260000000*q
 (n₀:ℤ)*29648850*((T:ℤ)+17600*H+1)+
 (dt:ℤ)*76761722*((T:ℤ)+2200*H+1)+
 ((dt:ℤ)*1100^2+(M:ℤ)*(10861^2-1100^2))*((T:ℤ)+24537*H+1)
def A9A (q o d:ℕ):ℤ:=
 (q:ℤ)*(626239996725310080*o+39473659046448000*d)
def ueB (q:ℕ) (W WF:ℤ) (H n₀ LG Lc ABk nX M dt o d:ℕ):ℤ:=
 let T:=260000000*q
 ((W+1)*(((T:ℤ)+1)*27370369-q*199862652892) -
  (((T:ℤ)+1)*209570952043602600-q*1906115681592013102750)) -
 ((W-WF+2)*(((T:ℤ)-H+1)*27348033-q*199624587578) -
  (((T:ℤ)-H+1)*209321322744003083-q*1903139685222017182928)) -
 2*(uhE q T H n₀ LG Lc ABk nX M+
  (ABk:ℤ)*(AEF 4765 2200 196 13537:ℤ)*((T:ℤ)+2200*H+1)+
  nX*(939232*((T:ℤ)+1)+12070166766*H)+AsB q H n₀ M dt)-A9A q o d
end
section
variable {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q)
section
theorem u1k (U:Finset I) (S:Finset K) (P:K->K[X]) (t:K[X]) (p:Data f U S P t)
  (ed:p.E.natDegree=U.card) (dd:p.D.natDegree+p.E.natDegree<=t.natDegree)
  {β:ℕ} (bl:β<=1) (AD1:β=0->p.AD1=true):
  (Fintype.card (p.Charge 2200 13537 (260000000*q+2200*UT q f.F) 7700 9761):ℤ)+
   (1-(β:ℤ))*(1658000*t.natDegree+4425000*U.card)*(260000000*q+2200*UT q f.F+1)
   <=AsB q (UT q f.F) (count f.k 0) U.card t.natDegree:=by
 let H:=UT q f.F
 let T:=260000000*q
 have le:p.E.natDegree<=t.natDegree:=by omega
 have Kw:(Fintype.card (ub7.Fixed.upc p.AD1 2200 13537 t.natDegree p.E.natDegree):ℤ)+
   (1-(β:ℤ))*(1658000*t.natDegree+4425000*U.card)<=76761722*t.natDegree:=by
  rcases (show β=0\/β=1 by omega) with rfl|rfl
  .rw[AD1 rfl]
   rw[show Fintype.card (ub7.Fixed.upc true 2200 13537 t.natDegree p.E.natDegree)=
    Fintype.card (ub7.Fixed.uru 2200 13537 t.natDegree p.E.natDegree) by rfl,
    ub7.Fixed.IDF _ _ le]
   omega
  cases p.AD1 with
  | false=>
   rw[show Fintype.card (ub7.Fixed.upc false 2200 13537 t.natDegree p.E.natDegree)=
    Fintype.card (ub7.Fixed.Cx7 2200 13537 t.natDegree) by rfl,
    ub7.Fixed.LIO]
   omega
  | true=>
   rw[show Fintype.card (ub7.Fixed.upc true 2200 13537 t.natDegree p.E.natDegree)=
    Fintype.card (ub7.Fixed.uru 2200 13537 t.natDegree p.E.natDegree) by rfl,
    ub7.Fixed.IDF _ _ le]
   omega
 have pc:=mul_le_mul_of_nonneg_right Kw
  (show (0:ℤ)<=260000000*q+2200*UT q f.F+1 by positivity)
 unfold ub7.Bcg.Charge
 rw[Fintype.card_sum,Fintype.card_sum,Fintype.card_sum,
  Fintype.card_prod,Fintype.card_prod,ub7.Mandatory.count,
  Fintype.card_prod,ub7.Mandatory.count,Fintype.card_prod,HUA,Fintype.card_subtype]
 simp only[Fintype.card_fin]
 unfold AsB count
 rw[ed] at dd
 have v:((p.D.natDegree:ℤ)+U.card)<=t.natDegree:=by omega
 have h:=mul_le_mul_of_nonneg_right v
  (show (0:ℤ)<=1100^2*((260000000:ℤ)*q+24537*H+1) by positivity)
 dsimp only[H] at h
 rw[show (7700*(7700+1)/2:ℕ)=29648850 by decide,show (2200/2:ℕ)=1100 by decide]
 push_cast
 rw[ed] at pc ⊢
 linarith only[h,pc]
end
section
noncomputable def BCd (U:Finset I) (L dt B:ℕ):=ufJ f U L+8800*dt+B
noncomputable def effective (U:Finset I) (L dt B:ℕ):=BCd f U L dt B+2200*(f.WF-1048574)
end
end
open ub7.ulB
section
def uky (q H e β:ℕ):ℤ:=
 (197321300+4840000*(β:ℤ))*e*(260000000*q+2200*H+1)
def ula (q H M dt β:ℕ):ℤ:=
 (1-(β:ℤ))*(1658000*dt+4425000*M)*(260000000*q+2200*H+1)
def uhF (q:ℕ) (W WF:ℤ) (H n₀ LG Lc ABk nX M dt o d e β:ℕ):ℤ:=
 ueB q (W+11000*e) WF H n₀ LG Lc ABk nX M dt o d
    +2*ula q H M dt β-uky q H e β
def ugR (t n₀ LG Lc L M dt B o d e β E:ℕ):Prop:=
 31847986621655+120384519*Lc+8807519647*o+555162605*d<
 100000000*t+138041932*n₀+129266907*LG+511442709*L+217246502*M+148387888*dt+81674*B+2298235*E+
  (if β=0 then 176774920*e+12129838*dt+32373060*M else 159070331*e)
theorem u7U (q:ℕ) (W WF:ℤ) (H n₀ LG Lc ABk nX M dt o d e β:ℕ)
  (hp:0<q) (hl:5*q<=H) (hi:H<=42*q)
  (p0:0<uhF q W WF (5*q) n₀ LG Lc ABk nX M dt o d e β)
  (p1:0<uhF q W WF (42*q) n₀ LG Lc ABk nX M dt o d e β):
  0<uhF q W WF H n₀ LG Lc ABk nX M dt o d e β:=by
 have eq:(37*(q:ℤ))*uhF q W WF H n₀ LG Lc ABk nX M dt o d e β=
   ((42*(q:ℤ))-H)*uhF q W WF (5*q) n₀ LG Lc ABk nX M dt o d e β+
   ((H:ℤ)-5*q)*uhF q W WF (42*q) n₀ LG Lc ABk nX M dt o d e β:=by
  unfold uhF ueB ula uky uhE uc6 AsB
  push_cast;ring
 by_contra! hle
 have hL:37*(q:ℤ)*uhF q W WF H n₀ LG Lc ABk nX M dt o d e β<=0:=
  mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
 have h1:0<=(H:ℤ)-5*q:=by omega
 have h2:0<=42*(q:ℤ)-H:=by omega
 rcases (show 0<(H:ℤ)-5*q\/0<42*(q:ℤ)-H by omega) with a | a
 .have:=mul_pos a p1;have:=mul_nonneg h2 p0.le;omega
 .have:=mul_pos a p0;have:=mul_nonneg h1 p1.le;omega
end
section
theorem u7B
  (t n₀ LG Lc ABk nX L M dt B o d e β:ℕ)
  (part:n₀+LG+Lc+ABk+nX=2097152)
  (bl:β<=1) (pass:ugR t n₀ LG Lc L M dt B o d e β nX):
  0<uhF 1 (9138*A48-1+392*(ABk:ℤ)+392*nX+6262*L+2200*Lc+10384*M+8800*dt+B)
    ((t:ℤ)+5242874) (5*1) n₀ LG Lc ABk nX M dt o d e β:=by
 have nr:(ABk:ℤ)=2097152-(n₀:ℤ)-LG-Lc-nX:=by omega
 rcases (show β=0\/β=1 by omega) with rfl|rfl<;>
  norm_num[ugR,uhF,ula,uky,ueB,uhE,uc6,AEF,A48,AsB,A9A,
   ulu.1,ulu.2,
   ult.1,ult.2,
   ulx.1,ulx.2,
   ulw.1,ulw.2,
   ulv.1,ulv.2,
   ulz.1,ulz.2,
   uly.1,uly.2,
   ul1.1,ul1.2,
   ul0.1,ul0.2,nr] at pass ⊢<;>omega
theorem u7A
  (t n₀ LG Lc ABk nX L M dt B o d e β:ℕ)
  (part:n₀+LG+Lc+ABk+nX=2097152)
  (bl:β<=1) (pass:ugR t n₀ LG Lc L M dt B o d e β nX):
  0<uhF 1 (9138*A48-1+392*(ABk:ℤ)+392*nX+6262*L+2200*Lc+10384*M+8800*dt+B)
    ((t:ℤ)+5242874) (42*1) n₀ LG Lc ABk nX M dt o d e β:=by
 have nr:(ABk:ℤ)=2097152-(n₀:ℤ)-LG-Lc-nX:=by omega
 rcases (show β=0\/β=1 by omega) with rfl|rfl<;>
  norm_num[ugR,uhF,ula,uky,ueB,uhE,uc6,AEF,A48,AsB,A9A,
   ulu.1,ulu.2,
   ult.1,ult.2,
   ulx.1,ulx.2,
   ulw.1,ulw.2,
   ulv.1,ulv.2,
   ulz.1,ulz.2,
   uly.1,uly.2,
   ul1.1,ul1.2,
   ul0.1,ul0.2,nr] at pass ⊢<;>omega
end
section
theorem u7D
  (t n₀ LG Lc ABk nX L M dt B o d e β:ℕ)
  (part:n₀+LG+Lc+ABk+nX=2097152)
  (bl:β<=1) (pass:ugR t n₀ LG Lc L M dt B o d e β nX):
  0<uhF 2 (9138*A48-1+392*(ABk:ℤ)+392*nX+6262*L+2200*Lc+10384*M+8800*dt+B)
    ((t:ℤ)+5242874) (5*2) n₀ LG Lc ABk nX M dt o d e β:=by
 have nr:(ABk:ℤ)=2097152-(n₀:ℤ)-LG-Lc-nX:=by omega
 rcases (show β=0\/β=1 by omega) with rfl|rfl<;>
  norm_num[ugR,uhF,ula,uky,ueB,uhE,uc6,AEF,A48,AsB,A9A,
   ulu.1,ulu.2,
   ult.1,ult.2,
   ulx.1,ulx.2,
   ulw.1,ulw.2,
   ulv.1,ulv.2,
   ulz.1,ulz.2,
   uly.1,uly.2,
   ul1.1,ul1.2,
   ul0.1,ul0.2,nr] at pass ⊢<;>omega
theorem u7C
  (t n₀ LG Lc ABk nX L M dt B o d e β:ℕ)
  (part:n₀+LG+Lc+ABk+nX=2097152)
  (bl:β<=1) (pass:ugR t n₀ LG Lc L M dt B o d e β nX):
  0<uhF 2 (9138*A48-1+392*(ABk:ℤ)+392*nX+6262*L+2200*Lc+10384*M+8800*dt+B)
    ((t:ℤ)+5242874) (42*2) n₀ LG Lc ABk nX M dt o d e β:=by
 have nr:(ABk:ℤ)=2097152-(n₀:ℤ)-LG-Lc-nX:=by omega
 rcases (show β=0\/β=1 by omega) with rfl|rfl<;>
  norm_num[ugR,uhF,ula,uky,ueB,uhE,uc6,AEF,A48,AsB,A9A,
   ulu.1,ulu.2,
   ult.1,ult.2,
   ulx.1,ulx.2,
   ulw.1,ulw.2,
   ulv.1,ulv.2,
   ulz.1,ulz.2,
   uly.1,uly.2,
   ul1.1,ul1.2,
   ul0.1,ul0.2,nr] at pass ⊢<;>omega
end
section
variable {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q)
def Cwy (U:Finset I) (S:Finset K) (P:K->K[X]) (t:K[X]) (p:Data f U S P t) (β:ℕ):Prop:=
  (Fintype.card (p.Charge 2200 13537 (260000000*q+2200*UT q f.F) 7700 9761):ℤ)
   +ula q (UT q f.F) U.card t.natDegree β<=
   AsB q (UT q f.F) (count f.k 0) U.card t.natDegree
theorem u8B (hq:q=1\/q=2) (ACs:5242874<=f.WF) (U:Finset I) (L dt B o d e β:ℕ) (bl:β<=1)
  (height:UT q f.F<=42*q) (lower:5*q<=UT q f.F)
  (nX:ℕ) (cnt:nX=(uhu f).card) (part:count f.k 0+count f.k 1+count f.k 3+(regular f).card+nX=2097152)
  (pass:ugR (f.WF-5242874) (count f.k 0) (count f.k 1) (count f.k 3) L U.card dt B o d e β nX):
  0<uhF q ((ufJ f U L+8800*dt+B:ℕ):ℤ) f.WF (UT q f.F)
   (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card nX U.card dt o d e β:=by
 have W:((ufJ f U L+8800*dt+B:ℕ):ℤ)=9138*A48-1+392*((regular f).card:ℤ)+392*nX+6262*L+
   2200*(count f.k 3:ℤ)+10384*U.card+8800*dt+B:=by
  have hc:(three f).card=count f.k 3:=rfl
  unfold ufJ A48
  omega
 rw[W]
 have F:(f.WF:ℤ)=((f.WF-5242874:ℕ):ℤ)+5242874:=by omega
 rw[F]
 apply u7U _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega) lower height
 .rcases hq with rfl|rfl
  .exact u7B _ _ _ _ _ _ _ _ _ _ _ _ _ _ part bl pass
  .exact u7D _ _ _ _ _ _ _ _ _ _ _ _ _ _ part bl pass
 .rcases hq with rfl|rfl
  .exact u7A _ _ _ _ _ _ _ _ _ _ _ _ _ _ part bl pass
  .exact u7C _ _ _ _ _ _ _ _ _ _ _ _ _ _ part bl pass
end
end udl.Exc73
end ProximityPrize.SubmissionBinaryLower.ueX
