import ProximityPrize.SubmissionBinaryLower.BlockInfGain51
import ProximityPrize.SubmissionBinaryLower.GainShape68
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ueX
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY N)
open ubi ubw ucq ucZ
open udD (G_val)
open ucK uck ucz udC ueS
open udH uda udR
open ucF (cut)
open udj (regular three interpolate)
open ucg (count)
open ubx (linePow udz)
open udo (CapWitness)
open ucV (evalXAt lineOrd)
open ucT.Weighted (ubm)
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
attribute [local irreducible] Jcl JQS
open uht
namespace udl.Exc73
private theorem a7:Jcl 4829 2200=41407790435/\JQS 4829 2200=0x9724a87dd2be:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem a8:Jcl 4827 2199=41355027922/\JQS 4827 2199=0x96e303afdc26:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
section
noncomputable def uhu {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):Finset I:=
 Finset.univ.filter fun i=>f.k i=2/\i ∉ regular f
def A48:ℕ:=1476900
noncomputable def ufJ {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (U:Finset I) (L:ℕ):ℕ:=
 9138*A48+392*(regular f).card+520*(uhu f).card+6262*L+2200*(three f).card+10384*(U).card-1
noncomputable def ucC {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (U:Finset I) (i:I):ℕ:=
 if f.k i=0 then 0
 else if f.k i=1 then (if i∈U then 0 else 4569)
 else if f.k i=2 then (if i∈regular f then 4765 else 4829)
 else 5669
noncomputable def ufg {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 if i∈regular f then 196 else if i∈uhu f then 260 else 0
def uc6 (q T H m k:ℕ):ℤ:=
 (Jcl m 2200:ℤ)*(T+1)-q*JQS m 2200 -
  ((Jcl (m-k) 2199:ℤ)*((T:ℤ)-H+1)-q*JQS (m-k) 2199)
def uhE (q T H:ℕ) (n₀ n₁ n₃ nᵣ nₑ M:ℕ):ℤ:=
 (n₀:ℤ)*uc6 q T H 0 0 +
 (n₁:ℤ)*uc6 q T H 4569 1 +
 (nₑ:ℤ)*uc6 q T H 4829 2 +
 (nᵣ:ℤ)*uc6 q T H 4765 2 +
 (n₃:ℤ)*uc6 q T H 5669 3 +
 (M:ℤ)*(uc6 q T H 0 1-uc6 q T H 4569 1)
theorem un7 {u₀ u₁:I->K} {q:ℕ}
  (f:Model u₀ u₁ q) (U:Finset I) (u1:∀i∈U,f.k i=1) (T H:ℕ) (kcap: ∀ i,f.k i<=3):
  let ak:=Finset.univ.filter fun i:I=> f.k i=2/\i ∉ regular f
  (∑ i:I,uc6 q T H (ucC f U i) (f.k i)) =
   uhE q T H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card ak.card (U).card:=by
 dsimp only
 let s0:=Finset.univ.filter fun i:I=> f.k i=0
 let s1:=Finset.univ.filter fun i:I=> f.k i=1
 let ab:=Finset.univ.filter fun i:I=> f.k i=2/\i ∉ regular f
 let ai:=regular f
 let s3:=Finset.univ.filter fun i:I=> f.k i=3
 have aj: ∀ i:I,
   uc6 q T H (ucC f U i) (f.k i) =
   (if i∈s0 then uc6 q T H 0 0 else 0) +
   (if i∈s1 then uc6 q T H 4569 1 else 0) +
   (if i∈ab then uc6 q T H 4829 2 else 0) +
   (if i∈ai then uc6 q T H 4765 2 else 0) +
   (if i∈s3 then uc6 q T H 5669 3 else 0) +
   (if i∈U then uc6 q T H 0 1-uc6 q T H 4569 1 else 0):=by
  intro i
  have hk:=kcap i
  have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=> h (Finset.mem_filter.mp hr).2.1
  by_cases hj:i∈U
  ·have a9:=u1 i hj
   have nr:=notreg (by omega)
   simp[s0,s1,ab,ai,s3,a9,nr,ucC,hj]
  interval_cases a9:f.k i
  ·have nr:=notreg (by decide);simp[s0,s1,ab,ai,s3,a9,nr,ucC,hj]
  ·have nr:=notreg (by decide);simp[s0,s1,ab,ai,s3,a9,nr,ucC,hj]
  ·by_cases hr:i∈regular f<;>simp[s0,s1,ab,ai,s3,a9,hr,ucC,hj]
  ·have nr:=notreg (by decide);simp[s0,s1,ab,ai,s3,a9,nr,ucC,hj]
 simp only[aj,Finset.sum_add_distrib,← Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
 rfl
end
section
theorem un6 {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q)
  (U:Finset I) (u1:∀i∈U,f.k i=1) (kcap: ∀ i,f.k i<=3) (wfLo:5242874<=f.WF) (wfHi:f.WF<=5611682)
  (L:ℕ) (Az:Finset I) (low:L<=(Az.filter fun i=>f.k i=0).card) (many:A48<=Az.card) (forced:three f ⊆ Az) (joint:U ⊆ Az)
  :
  ufJ f U L < ∑ i:I,if i∈Az then 2*ub7.fitted (f.k i) (ucC f U i) 7700 (9761) (i∈U) else 2*ufg f i:=by
 have hsplit (i:I):
   ((if i∈Az then 2*ub7.fitted (f.k i) (ucC f U i) 7700 (9761) (i∈U) else 2*ufg f i:ℕ):ℤ) =
    (if i∈regular f then (392:ℤ) else 0) +
    (if i∈uhu f then (520:ℤ) else 0) +
    (if i∈three f then (2200:ℤ) else 0) +
    (if i∈Az then (9138:ℤ)+(if f.k i=0 then 6262 else 0) else 0) +
    (if i∈U then (10384:ℤ) else 0):=by
  have hk:=kcap i
  have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=> h (Finset.mem_filter.mp hr).2.1
  by_cases hj:i∈U
  ·have a9:=u1 i hj
   have nr:=notreg (by omega)
   have hA:=joint hj
   simp[hA,nr,three,a9,uhu,ucC,ub7.fitted,hj]
  by_cases hA:i∈Az
  ·interval_cases a9:f.k i
   ·have nr:=notreg (by decide);simp[hA,nr,three,a9,uhu,ucC,ub7.fitted,hj]
   ·have nr:=notreg (by decide);simp[hA,nr,three,a9,uhu,ucC,ub7.fitted,hj]
   ·by_cases hr:i∈regular f<;>simp[hA,hr,three,a9,uhu,ucC,ub7.fitted,hj]
   ·have nr:=notreg (by decide);simp[hA,nr,three,a9,uhu,ucC,ub7.fitted,hj]
  ·have n3:i ∉ three f:=fun h3=> hA (forced h3)
   by_cases hr:i∈regular f<;>simp[hA,hr,n3,ufg,uhu,hj]<;>split_ifs<;>simp
 have ab:((∑ i:I,if i∈Az then 2*ub7.fitted (f.k i) (ucC f U i) 7700 (9761) (i∈U) else 2*ufg f i:ℕ):ℤ) =
   392*((regular f).card:ℤ)+520*((uhu f).card:ℤ)+2200*((three f).card:ℤ)+9138*(Az.card:ℤ) +
   6262*((Az.filter fun i=> f.k i=0).card:ℤ)+10384*((U).card:ℤ):=by
  rw[Nat.cast_sum]
  simp only[hsplit,Finset.sum_add_distrib,← Finset.sum_filter,
   Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
  ring
 apply Int.ofNat_lt.mp
 rw[ab]
 unfold ufJ A48 at *
 omega
def uj2 (u₀ u₁:I->K) (q:ℕ) (S:Finset K) (P:K->K[X]) (Az:K->Finset I):Prop:=
 ∃ (Q:Jas (Polynomial K)) (E:Finset K),Q≠0/\Q.natDegree<=22337/\
  E.card<=2097152*(42*q)/\
  (∀ j a,((Q.coeff j).coeff a).natDegree<=260092400*q)/\
  ubm Q wY<=24500000000/\
  (∀ z∈S,z ∉ E->BCHKSSubstitutionVanish.triEval Q z (P z)=0)/\
  (∀ z∈S,(ubm Q wY:ℤ) -
   (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(4569:ℤ)*((Az z).card-(A48:ℤ))<=390000000)
def xb (q:ℕ):CapWitness:=
 ⟨true,969,8959992043,175,135,428190,15299839649,(if q=1 then 24257734540 else 40866644562),0,0⟩
open ucb
theorem pay47 {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
  {S:Finset K} {P:K->K[X]} {Az:K->Finset I}
  (paid:uj2 u₀ u₁ q S P Az):
  YNB u₀ u₁ q S P Az (0x3b7045cec4ff8000*q):=by
 obtain ⟨Q,E,qn,qd,exc,ht,wt,van,deficit⟩:=paid
 have ticket:SliceTicket u₀ u₁ q (S \ E) P Az (0x3b7045cebf099f00*q):=
  SliceTicket.lineOrder Q 4569 22337 (260092400*q) 24500000000 390000000
   (xb q) (by rcases hq with rfl|rfl<;>decide +kernel) qn qd ht wt
   (fun z hz=> van z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
   (fun z hz=> by
    have h:=deficit z (Finset.mem_sdiff.mp hz).1
    have ha:A48<=ubx.A:=by decide
    omega)
 refine ⟨E,1,fun _=> S \ E,fun _=> 0x3b7045cebf099f00*q,fun _=> Finset.sdiff_subset,?_,fun _=> ticket,?_⟩
 ·intro z hz
  by_cases he:z∈E
  ·exact Finset.mem_union_left _ he
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,he⟩⟩)
 ·rw[Fin.sum_univ_one];omega
end
section
def slot (q H n₀ M dt:ℕ):ℤ:=
 let T:=260000000*q
 (n₀:ℤ)*29648850*((T:ℤ)+17600*H+1)+
 (dt:ℤ)*76761722*((T:ℤ)+2200*H+1)+
 ((dt:ℤ)*1100^2+(M:ℤ)*(10861^2-1100^2))*((T:ℤ)+24537*H+1)
def graphBill (q o d:ℕ):ℤ:=
 (q:ℤ)*(if 2<=o then 0xb1b12dc6d5cfa80+0x8e067ecf935b60*(d:ℤ) else 0x8b0d9f584f43280*o+0x8c3d157172cb80*d)
def ueB (q:ℕ) (W WF:ℤ) (H n₀ n₁ n₃ nᵣ nₑ M dt o d:ℕ):ℤ:=
 let T:=260000000*q
 ((W+1)*(((T:ℤ)+1)*27370369-q*199862652892) -
  (((T:ℤ)+1)*0x2e88baba7cca2a8-q*0x6754ab415fcd861e9e)) -
 ((W-WF+2)*(((T:ℤ)-H+1)*27348033-q*199624587578) -
  (((T:ℤ)-H+1)*0x2e7a8a24e123a0b-q*0x672b5e64717710acd0)) -
 2*(uhE q T H n₀ n₁ n₃ nᵣ nₑ M +
  (nᵣ:ℤ)*(feeRows 4765 2200 196 13537:ℤ)*((T:ℤ)+2200*H+1) +
  nₑ*(1279200*((T:ℤ)+1)+16590942030*H)+slot q H n₀ M dt)-graphBill q o d
end
section
variable {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q)
section
theorem u1k (U:Finset I) (S:Finset K) (P:K->K[X]) (t:K[X]) (p:Data f U S P t)
  (ed:p.E.natDegree=U.card) (dd:p.D.natDegree+p.E.natDegree<=t.natDegree)
  {β:ℕ} (bl:β<=1) (tight:β=0->p.tight=true):
  (Fintype.card (p.Charge 2200 13537 (260000000*q+2200*mixed q f.F) 7700 9761):ℤ)+
   (1-(β:ℤ))*(1658000*t.natDegree+4425000*U.card)*(260000000*q+2200*mixed q f.F+1)
   <=slot q (mixed q f.F) (count f.k 0) U.card t.natDegree:=by
 let H:=mixed q f.F
 let T:=260000000*q
 have le:p.E.natDegree<=t.natDegree:=by omega
 have cap:(Fintype.card (ub7.Fixed.upc p.tight 2200 13537 t.natDegree p.E.natDegree):ℤ)+
   (1-(β:ℤ))*(1658000*t.natDegree+4425000*U.card)<=76761722*t.natDegree:=by
  rcases (show β=0\/β=1 by omega) with rfl|rfl
  ·rw[tight rfl]
   rw[show Fintype.card (ub7.Fixed.upc true 2200 13537 t.natDegree p.E.natDegree)=
    Fintype.card (ub7.Fixed.uru 2200 13537 t.natDegree p.E.natDegree) by rfl,
    ub7.Fixed.kpy _ _ le]
   omega
  cases p.tight with
  | false=>
   rw[show Fintype.card (ub7.Fixed.upc false 2200 13537 t.natDegree p.E.natDegree)=
    Fintype.card (ub7.Fixed.kpn 2200 13537 t.natDegree) by rfl,
    ub7.Fixed.col_count]
   omega
  | true=>
   rw[show Fintype.card (ub7.Fixed.upc true 2200 13537 t.natDegree p.E.natDegree)=
    Fintype.card (ub7.Fixed.uru 2200 13537 t.natDegree p.E.natDegree) by rfl,
    ub7.Fixed.kpy _ _ le]
   omega
 have pc:=mul_le_mul_of_nonneg_right cap
  (show (0:ℤ)<=260000000*q+2200*mixed q f.F+1 by positivity)
 unfold ub7.FixedData.Charge
 rw[Fintype.card_sum,Fintype.card_sum,Fintype.card_sum,
  Fintype.card_prod,Fintype.card_prod,ub7.Mandatory.count,
  Fintype.card_prod,ub7.Mandatory.count,Fintype.card_prod,box_card,Fintype.card_subtype]
 simp only[Fintype.card_fin]
 unfold slot count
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
noncomputable def workload (U:Finset I) (L dt B:ℕ):=ufJ f U L+8800*dt+B
noncomputable def effective (U:Finset I) (L dt B:ℕ):=workload f U L dt B +2200*(f.WF-1048574)
end
end
open ub7.ulB
section
def uky (q H e β:ℕ):ℤ:=
 (197321300+4840000*(β:ℤ))*e*(260000000*q+2200*H+1)
def ula (q H M dt β:ℕ):ℤ:=
 (1-(β:ℤ))*(1658000*dt+4425000*M)*(260000000*q+2200*H+1)
def uhF (q:ℕ) (W WF:ℤ) (H n₀ n₁ n₃ nᵣ nₑ M dt o d e β:ℕ):ℤ:=
 ueB q (W+11000*e) WF H n₀ n₁ n₃ nᵣ nₑ M dt o d
  + 2*ula q H M dt β-uky q H e β
def ugR (t n₀ n₁ n₃ L M dt B o d e β E:ℕ):Prop:=
 31668845021976+120384519*n₃+(if 2<=o then 11254876272+562235868*d else 8807519647*o+555162605*d) <
 100000000*t+138041932*n₀+129266907*n₁+511442709*L+217246502*M+148387888*dt+81674*B+2682309*E+
  (if β=0 then 176774920*e+12129838*dt+32373060*M else 159070331*e)
theorem yV (q:ℕ) (W WF:ℤ) (H n₀ n₁ n₃ nᵣ nₑ M dt o d e β:ℕ)
  (hp:0<q) (hl:5*q<=H) (hi:H<=42*q)
  (p0:0 < uhF q W WF (5*q) n₀ n₁ n₃ nᵣ nₑ M dt o d e β)
  (p1:0 < uhF q W WF (42*q) n₀ n₁ n₃ nᵣ nₑ M dt o d e β):
  0 < uhF q W WF H n₀ n₁ n₃ nᵣ nₑ M dt o d e β:=by
 have eq:(37*(q:ℤ))*uhF q W WF H n₀ n₁ n₃ nᵣ nₑ M dt o d e β =
   ((42*(q:ℤ))-H)*uhF q W WF (5*q) n₀ n₁ n₃ nᵣ nₑ M dt o d e β +
   ((H:ℤ)-5*q)*uhF q W WF (42*q) n₀ n₁ n₃ nᵣ nₑ M dt o d e β:=by
  unfold uhF ueB ula uky uhE uc6 slot
  push_cast;ring
 by_contra! hle
 have hL:37*(q:ℤ)*uhF q W WF H n₀ n₁ n₃ nᵣ nₑ M dt o d e β<=0:=
  mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
 have h1:0<=(H:ℤ)-5*q:=by omega
 have h2:0<=42*(q:ℤ)-H:=by omega
 rcases (show 0<(H:ℤ)-5*q\/0<42*(q:ℤ)-H by omega) with a|a
 ·have:=mul_pos a p1;have:=mul_nonneg h2 p0.le;omega
 ·have:=mul_pos a p0;have:=mul_nonneg h1 p1.le;omega
end
section
theorem zj
  (t n₀ n₁ n₃ nᵣ nₑ L M dt B o d e β:ℕ)
  (part:n₀+n₁+n₃+nᵣ+nₑ=2097152)
  (bl:β<=1) (pass:ugR t n₀ n₁ n₃ L M dt B o d e β nₑ):
  0 < uhF 1 (9138*A48-1+392*(nᵣ:ℤ)+520*nₑ+6262*L+2200*n₃+10384*M+8800*dt+B)
    ((t:ℤ)+5242874) (5*1) n₀ n₁ n₃ nᵣ nₑ M dt o d e β:=by
 have nr:(nᵣ:ℤ)=2097152-(n₀:ℤ)-n₁-n₃-nₑ:=by omega
 rcases (show β=0\/β=1 by omega) with rfl|rfl <;>
  norm_num[ugR,uhF,ula,uky,ueB,uhE,uc6,feeRows,A48,slot,graphBill,
   ulu.1,ulu.2,
   ult.1,ult.2,
   ulx.1,ulx.2,
   ulw.1,ulw.2,
   ulv.1,ulv.2,
   a7.1,a7.2,a8.1,a8.2,ulz.1,ulz.2,
   uly.1,uly.2,
   ul1.1,ul1.2,
   ul0.1,ul0.2,nr] at pass ⊢<;>split_ifs at pass ⊢<;>omega
theorem zp
  (t n₀ n₁ n₃ nᵣ nₑ L M dt B o d e β:ℕ)
  (part:n₀+n₁+n₃+nᵣ+nₑ=2097152)
  (bl:β<=1) (pass:ugR t n₀ n₁ n₃ L M dt B o d e β nₑ):
  0 < uhF 1 (9138*A48-1+392*(nᵣ:ℤ)+520*nₑ+6262*L+2200*n₃+10384*M+8800*dt+B)
    ((t:ℤ)+5242874) (42*1) n₀ n₁ n₃ nᵣ nₑ M dt o d e β:=by
 have nr:(nᵣ:ℤ)=2097152-(n₀:ℤ)-n₁-n₃-nₑ:=by omega
 rcases (show β=0\/β=1 by omega) with rfl|rfl <;>
  norm_num[ugR,uhF,ula,uky,ueB,uhE,uc6,feeRows,A48,slot,graphBill,
   ulu.1,ulu.2,
   ult.1,ult.2,
   ulx.1,ulx.2,
   ulw.1,ulw.2,
   ulv.1,ulv.2,
   a7.1,a7.2,a8.1,a8.2,ulz.1,ulz.2,
   uly.1,uly.2,
   ul1.1,ul1.2,
   ul0.1,ul0.2,nr] at pass ⊢<;>split_ifs at pass ⊢<;>omega
end
section
theorem zr
  (t n₀ n₁ n₃ nᵣ nₑ L M dt B o d e β:ℕ)
  (part:n₀+n₁+n₃+nᵣ+nₑ=2097152)
  (bl:β<=1) (pass:ugR t n₀ n₁ n₃ L M dt B o d e β nₑ):
  0 < uhF 2 (9138*A48-1+392*(nᵣ:ℤ)+520*nₑ+6262*L+2200*n₃+10384*M+8800*dt+B)
    ((t:ℤ)+5242874) (5*2) n₀ n₁ n₃ nᵣ nₑ M dt o d e β:=by
 have nr:(nᵣ:ℤ)=2097152-(n₀:ℤ)-n₁-n₃-nₑ:=by omega
 rcases (show β=0\/β=1 by omega) with rfl|rfl <;>
  norm_num[ugR,uhF,ula,uky,ueB,uhE,uc6,feeRows,A48,slot,graphBill,
   ulu.1,ulu.2,
   ult.1,ult.2,
   ulx.1,ulx.2,
   ulw.1,ulw.2,
   ulv.1,ulv.2,
   a7.1,a7.2,a8.1,a8.2,ulz.1,ulz.2,
   uly.1,uly.2,
   ul1.1,ul1.2,
   ul0.1,ul0.2,nr] at pass ⊢<;>split_ifs at pass ⊢<;>omega
theorem zx
  (t n₀ n₁ n₃ nᵣ nₑ L M dt B o d e β:ℕ)
  (part:n₀+n₁+n₃+nᵣ+nₑ=2097152)
  (bl:β<=1) (pass:ugR t n₀ n₁ n₃ L M dt B o d e β nₑ):
  0 < uhF 2 (9138*A48-1+392*(nᵣ:ℤ)+520*nₑ+6262*L+2200*n₃+10384*M+8800*dt+B)
    ((t:ℤ)+5242874) (42*2) n₀ n₁ n₃ nᵣ nₑ M dt o d e β:=by
 have nr:(nᵣ:ℤ)=2097152-(n₀:ℤ)-n₁-n₃-nₑ:=by omega
 rcases (show β=0\/β=1 by omega) with rfl|rfl <;>
  norm_num[ugR,uhF,ula,uky,ueB,uhE,uc6,feeRows,A48,slot,graphBill,
   ulu.1,ulu.2,
   ult.1,ult.2,
   ulx.1,ulx.2,
   ulw.1,ulw.2,
   ulv.1,ulv.2,
   a7.1,a7.2,a8.1,a8.2,ulz.1,ulz.2,
   uly.1,uly.2,
   ul1.1,ul1.2,
   ul0.1,ul0.2,nr] at pass ⊢<;>split_ifs at pass ⊢<;>omega
end
section
variable {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q)
def Allowance (U:Finset I) (S:Finset K) (P:K->K[X]) (t:K[X]) (p:Data f U S P t) (β:ℕ):Prop:=
 (Fintype.card (p.Charge 2200 13537 (260000000*q+2200*mixed q f.F) 7700 9761):ℤ)
  + ula q (mixed q f.F) U.card t.natDegree β <=
  slot q (mixed q f.F) (count f.k 0) U.card t.natDegree
theorem u8B (hq:q=1\/q=2) (wfLo:5242874<=f.WF) (U:Finset I) (L dt B o d e β:ℕ) (bl:β<=1)
  (height:mixed q f.F<=42*q) (lower:5*q<=mixed q f.F)
  (nₑ:ℕ) (cnt:nₑ=(uhu f).card) (part:count f.k 0+count f.k 1+count f.k 3+(regular f).card+nₑ=2097152)
  (pass:ugR (f.WF-5242874) (count f.k 0) (count f.k 1) (count f.k 3) L U.card dt B o d e β nₑ):
  0< uhF q ((ufJ f U L+8800*dt+B:ℕ):ℤ) f.WF (mixed q f.F)
   (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card nₑ U.card dt o d e β:=by
 have W:((ufJ f U L+8800*dt+B:ℕ):ℤ)=9138*A48-1+392*((regular f).card:ℤ)+520*nₑ+6262*L+
   2200*(count f.k 3:ℤ)+10384*U.card+8800*dt+B:=by
  have hc:(three f).card=count f.k 3:=rfl
  unfold ufJ A48
  omega
 rw[W]
 have F:(f.WF:ℤ)=((f.WF-5242874:ℕ):ℤ)+5242874:=by omega
 rw[F]
 apply yV _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega) lower height
 ·rcases hq with rfl|rfl
  ·exact zj _ _ _ _ _ _ _ _ _ _ _ _ _ _ part bl pass
  ·exact zr _ _ _ _ _ _ _ _ _ _ _ _ _ _ part bl pass
 ·rcases hq with rfl|rfl
  ·exact zp _ _ _ _ _ _ _ _ _ _ _ _ _ _ part bl pass
  ·exact zx _ _ _ _ _ _ _ _ _ _ _ _ _ _ part bl pass
end
end udl.Exc73
end ProximityPrize.SubmissionBinaryLower.ueX
