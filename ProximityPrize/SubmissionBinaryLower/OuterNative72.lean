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
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary ubY
open ubi ubw ucZ ucK ucb
open scoped Classical BigOperators
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "jK" => algebraMap K L
local notation "I" => BinaryIRSProfile.Index
local notation (priority:=high) "X" => Polynomial.X
variable {Kc Kl:I->K} {q:ℕ} {f:Model Kc Kl q} {z:K} {p:K[X]} {a:Finset I}
theorem C6i (d:yK f z p a):d.D.gj 0=BG3 (cf f.F 1 0) z:=by
 have even:d.D.f1.coeff 0=d.D.gj 0:=by simpa using d.D.ukh 0
 have eq:d.D.f1=(ZG f.F z).coeff 1:=by
  rw[<-d.AV0]
  unfold ubY.Mt.f1
  rfl
 rw[<-even,eq]
 simp only[BG3,cf,ZG,Polynomial.coeff_map,Polynomial.coe_mapRingHom]
theorem FmD (d:yK f z p a) {h:K[X][X]}
  (ok:Clear BinaryIRSProfile.domain f.F h z)
  (ct:Ije BinaryIRSProfile.domain f.F h z):
  (Bmr d.D).card<=h.natDegree:=by
 let r:=(BG3 h z).map jK
 have inj:Function.Injective jK:=(algebraMap K L).injective
 have rn:r≠0:=(Polynomial.map_ne_zero_iff inj).mpr ok.hn
 have rd:r.natDegree=h.natDegree:=(natDegree_map_eq_of_injective inj _).trans ok.degree
 have sub:Bmr d.D⊆r.roots.toFinset:=by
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
  have h2:d.D.gj 2=BG3 (cf f.F 1 4) z:=d.leading_specialization
  have h1:d.D.gj 1=BG3 (cf f.F 1 2) z:=d.middle_specialization
  rw[h2] at ha hl
  rw[h1] at hb
  rw[C6i d] at hc
  apply ct l off _ ha hb hc
  rw[<-(shape f.slope f.invariant).1]
  unfold BG3 at hl ⊢
  rw[derivative_map,derivative_map] at hl
  exact hl
 exact (Finset.card_le_card sub).trans ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans rd.le))
def A8R (f:Model Kc Kl q) (S:Finset K):Prop:=
 ∃ h:K[X][X],Gate f.F h (UT q f.F)/\ h.natDegree<=428676/\
   ∀z∈S,Clear BinaryIRSProfile.domain f.F h z/\ Ije BinaryIRSProfile.domain f.F h z
theorem ready (f:Model Kc Kl q) (fw:f.WF<=5671550) (ht:UT q f.F<=42*q):
 ∃ E:Finset K,E.card<=470000000*q/\∀ S:Finset K,(∀z∈S,z∉E)->A8R f S:=by
 obtain ⟨h,E,g,d,ec,t⟩:=ASX BinaryIRSProfile.domain BinaryIRSProfile.card_index f.irreducible.ne_zero f.slope f.invariant f.Uu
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
open udD (VJ)
open ucK uck ucz udC ueS
open udH uda udR
open ucF (MG)
open udj (regular three interpolate uxF)
open ucg (count)
open ubx (Tg udz)
open udo (AQc)
open ucV (yN YJ)
open ucT.Weighted (Vi)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6500
private theorem G1o {R:Type} [Fintype R] (m s b J T:ℕ)
  (lo:2*m<=J+s) (hi:b<=m) (n:ℕ) (g:R->ℕ)
  (cnt:Fintype.card R=n) (eq:∀j,g j=m):
  (∑j,Fintype.card (ubo.ATL (g j) s b J T))=
  n*(AEF m s b J*(T+1)):=by
 simp only[eq,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,cnt,
  ubo.CRD m s b J T lo hi]
 rfl
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
attribute [local irreducible] Qc Sv
namespace Wr72
private theorem uow:
  PU 1048575 4023 22894 4024=
   ![8098300,21719640600,0,22774661282324700,68722540419414782250,0,0,0]:=
 AGC (by decide+kernel)
private theorem uox:
  PU 1048575 4023 22894 22894=
   ![84021745,1043535329850,0,1094224894936612335,16851151394665623364020,0,0,0]:=AGB uow (by decide+kernel)
private theorem uoy:
  AiE 1048575 4023 22894=
   (84021745,1043535329850,1094224894936612335,16851151394665623364020):=by
 rw[uj1,uox];rfl
private theorem uot:
  PU 1048575 4022 22889 4023=
   ![8094276,21703452048,0,22757686379505576,68654250385373446398,0,0,0]:=
 AGC (by decide+kernel)
private theorem uou:
  PU 1048575 4022 22889 22889=
   ![83982761,1042820966682,0,1093475831694078554,16835929433782096977639,0,0,0]:=AGB uot (by decide+kernel)
private theorem uov:
  AiE 1048575 4022 22889=
   (83982761,1042820966682,1093475831694078554,16835929433782096977639):=by
 rw[uj1,uou];rfl
private theorem uym:
  Qc 7662 4023=185068784103/\Sv 7662 4023=1217503652901572:=
 ubt.O3 (by decide+kernel)
private theorem uyn:
  Qc 7662 4022=185032804170/\Sv 7662 4022=1217192906952331:=
 ubt.O3 (by decide+kernel)
private theorem uyo:
  Qc 7661 4022=184979253633/\Sv 7661 4022=1216720668769888:=
 ubt.O3 (by decide+kernel)
private theorem uyp:
  Qc 7660 4022=184925711141/\Sv 7660 4022=1216248553852935:=
 ubt.O3 (by decide+kernel)
private theorem uyq:
  Qc 8103 4023=209473823328/\Sv 8103 4023=1438060650477830:=
 ubt.O3 (by decide+kernel)
private theorem uyr:
  Qc 8101 4022=209318476013/\Sv 8101 4022=1436638883982408:=
 ubt.O3 (by decide+kernel)
private theorem uyk:
  Qc 9435 4023=292689045474/\Sv 9435 4023=2263867119515246:=
 ubt.O3 (by decide+kernel)
private theorem uyl:
  Qc 9432 4022=292426464735/\Sv 9432 4022=2261148486814191:=
 ubt.O3 (by decide+kernel)
def BL9 (q:ℕ):AQc:=
 ⟨true,1206,11038920823,241,121,427964,13108125664,(if q=1 then 24144949335 else 41736963700),0,0⟩
theorem B1K (q:ℕ) (hq:q=1\/q=2):
  uhe.A1e 7662 38985 41568656453 333884862 q (452746516*q)
   (5936200000000000000*q) (BL9 q)=true:=by
 rcases hq with rfl | rfl<;>decide+kernel
noncomputable def ufJ {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q):ℕ:=
 15324*ACO+882*(regular f).card+0*235680+3546*(three f).card -
  0*(f.WF-5242874)-1
noncomputable def jQ {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q) (i:I):ℕ:=
 if f.k i=0 then 7662
 else if f.k i=1 then 7662
 else if f.k i=2 then (if i∈regular f then 8103 else 7662)
 else 9435
noncomputable def ufg {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q) (i:I):ℕ:=
 if i∈regular f then 441 else 0
def uc6 (q T H m k:ℕ):ℤ:=
 (Qc m 4023:ℤ)*(T+1)-q*Sv m 4023 -
  ((Qc (m-k) 4022:ℤ)*((T:ℤ)-H+1)-q*Sv (m-k) 4022)
def uhE (q T H:ℕ) (n₀ LG Lc ABk nX:ℕ):ℤ:=
 (n₀:ℤ)*uc6 q T H 7662 0+
 (LG:ℤ)*uc6 q T H 7662 1+
 (nX:ℤ)*uc6 q T H 7662 2+
 (ABk:ℤ)*uc6 q T H 8103 2+
 (Lc:ℤ)*uc6 q T H 9435 3
def ueB (q:ℕ) (W WF:ℤ) (H n₀ LG Lc ABk nX:ℕ):ℤ:=
 let T:=452577550*q
 ((W+1)*(((T:ℤ)+1)*84021745-q*1043535329850) -
  (((T:ℤ)+1)*1094224894936612335-q*16851151394665623364020)) -
 ((W-WF+2)*(((T:ℤ)-H+1)*83982761-q*1042820966682) -
  (((T:ℤ)-H+1)*1093475831694078554-q*16835929433782096977639)) -
 2*(uhE q T H n₀ LG Lc ABk nX+
  (ABk:ℤ)*(AEF 8103 4023 441 22893:ℤ)*((T:ℤ)+4023*H+1))
def ug6 (q:ℕ) (upper:Bool) (t n₀ LG Lc nX:ℤ):ℤ:=
 if q=1 then
  if upper=false then
   -12085890720736215229705+38007669478631629*t+96934209615205772*n₀+48463612311180884*LG-45609301013236076*Lc+296733420606*nX
  else
   -12085853220870965145559+38007665951355667*t+96934800365603912*n₀+48464207559824132*LG-45605223609764144*Lc+896479633182*nX
 else
  if upper=false then
   -24171781414771763584094+76015338873280497*t+193868419016225486*n₀+96927224515276784*LG-91218601925693862*Lc+593466841212*nX
  else
   -24171706415041263415802+76015331818728573*t+193869600517021766*n₀+96928415012563280*LG-91210447118749998*Lc+1792959266364*nX
theorem unk (q:ℕ) (hq:q=1\/q=2) (upper:Bool)
  (t:ℤ) (n₀ LG Lc ABk nX:ℕ) (partition:n₀+LG+Lc+ABk+nX=2097152):
  ueB q (15324*ACO-1+882*(ABk:ℤ)+0*(235680-t)+3546*(Lc:ℤ))
   (t+5242874) ((if upper then 42 else 0)*q) n₀ LG Lc ABk nX=
  ug6 q upper t n₀ LG Lc nX:=by
 have part:(ABk:ℤ)=2097152-(n₀:ℤ)-LG-Lc-nX:=by omega
 rcases hq with rfl | rfl<;>cases upper<;>
  norm_num[ueB,ug6,uhE,uc6,AEF,ACO,
   uym.1,uym.2,uyn.1,uyn.2,
   uyo.1,uyo.2,uyp.1,uyp.2,
   uyq.1,uyq.2,uyr.1,uyr.2,
   uyk.1,uyk.2,uyl.1,uyl.2,part]<;>
  ring
private theorem usC (q:ℕ) (W WF:ℤ) (H n₀ LG Lc ABk nX:ℕ)
  (hp:0<q) (hi:H<=42*q)
  (p0:0<ueB q W WF 0 n₀ LG Lc ABk nX)
  (p1:0<ueB q W WF (42*q) n₀ LG Lc ABk nX):
  0<ueB q W WF H n₀ LG Lc ABk nX:=by
 have eq:(42*(q:ℤ))*ueB q W WF H n₀ LG Lc ABk nX=
   ((42*(q:ℤ))-H)*ueB q W WF 0 n₀ LG Lc ABk nX+
   (H:ℤ)*ueB q W WF (42*q) n₀ LG Lc ABk nX:=by
  unfold ueB uhE uc6
  push_cast;ring
 by_contra! hle
 have hL:42*(q:ℤ)*ueB q W WF H n₀ LG Lc ABk nX<=0:=
  mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
 have h1:0<=(H:ℤ):=Int.natCast_nonneg H
 have h2:0<=42*(q:ℤ)-H:=by omega
 rcases (show 0<(H:ℤ)\/0<42*(q:ℤ)-H by omega) with a | a
 .have:=mul_pos a p1;have:=mul_nonneg h2 p0.le;omega
 .have:=mul_pos a p0;have:=mul_nonneg h1 p1.le;omega
def ulO (q:ℕ) (t n₀ LG Lc nX:ℤ):Prop:=
 0<ug6 q false t n₀ LG Lc nX/\
 0<ug6 q true t n₀ LG Lc nX
theorem usD (q:ℕ) (hq:q=1\/q=2)
  (t n₀ LG Lc nX:ℕ) (h3:Lc<=t) (hv:Lc<=96471) (A01:¬ulO q t n₀ LG Lc nX):
  1000*t+1275*(2*n₀+LG)<=317986000+1200*Lc:=by
 unfold ulO at A01
 push Not at A01
 by_cases h0:0<ug6 q false t n₀ LG Lc nX
 .have h1:=A01 h0
  rcases hq with rfl | rfl<;>unfold ug6 at h1<;>omega
 .have h1:ug6 q false t n₀ LG Lc nX<=0:=le_of_not_gt h0
  rcases hq with rfl | rfl<;>unfold ug6 at h1<;>omega
def uj2 (Kc Kl:I->K) (q:ℕ) (S:Finset K) (P:K->K[X]) (Az:K->Finset I):Prop:=
 ∃ (Q:Nd (Polynomial K)) (E:Finset K),Q≠0/\Q.natDegree<=38985/\
  E.card<=2097152*(42*q)/\
  (∀ j a,((Q.coeff j).coeff a).natDegree<=452746516*q)/\
  Vi Q wY<=41568656453/\
  (∀ z∈S,z ∉ E->BCHKSSubstitutionVanish.triEval Q z (P z)=0)/\
  (∀ z∈S,(Vi Q wY:ℤ) -
   (∑ i∈Az z,(YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i):ℤ))+
   2*(7662:ℤ)*((Az z).card-(ACO:ℤ))<=333884862)
private theorem un8 (W q T:ℕ) (h:1048575*22893<=W) (r:q*22893<=T+1):
  (AUh 1048575 W 4023 q T 22893 1:ℤ)=
   ((W:ℤ)+1)*(((T:ℤ)+1)*84021745-q*1043535329850) -
    (((T:ℤ)+1)*1094224894936612335-q*16851151394665623364020):=by
 have ss:=ulF 1048575 W 4023 q T 22893 1 (by decide) (by decide) h r
 dsimp only at ss;rw[uoy] at ss;dsimp only at ss;zify at ss;linear_combination ss
private theorem un5 (W WF q T H:ℕ) (hW:WF<=W) (hT:H<=T)
  (h:1048575*22888<=W-WF) (r:q*22888<=T-H+1):
  (AUh 1048575 (W-WF) 4022 q (T-H) 22888 2:ℤ)=
   ((W:ℤ)-WF+2)*(((T:ℤ)-H+1)*83982761-q*1042820966682) -
    (((T:ℤ)-H+1)*1093475831694078554-q*16835929433782096977639):=by
 have cs:=ulF 1048575 (W-WF) 4022 q (T-H) 22888 2 (by decide) (by decide) h r
 dsimp only at cs;rw[uov] at cs;dsimp only at cs;zify [hW,hT] at cs;linear_combination cs
private theorem usG
  {K':Type} [Field K'] [CharP K' 2]
  {I' R':Type*} [Fintype I'] [DecidableEq I'] [Fintype R']
  {w W WF s q T H J:ℕ} (hw:1<w) (hs:1<=s) (hH:H<=T)
  (x:I' ↪ K') (y:I'->K'[X]) (hy:∀ i,(y i).natDegree<=q)
  (k m b:I'->ℕ) (reg:R'->I') (br:R'->ℕ)
  (AIv:Finset I') (extra:ℕ)
  (cover:∀ i∈AIv,∃ r,reg r=i/\br r=extra)
  (marks:∀ i,b i≠0 ->∃ r,reg r=i/\br r=b i)
  (fc:UK w WF 1->K'[X]) (F:Wa (Polynomial K'))
  (heq:F=∑ e,cC (fc e)*ucS e.1) (height:UT q F<=H)
  (ADE:Irreducible F) (slope:F.natDegree=1) (inv:ADM F=0)
  (A5d:AAE w F<=WF) (hwf:w-1<=WF)
  (Ai0:Irreducible (AZy F)) (total:totalDegree F=5)
  (Uu:(F.coeff 1).natDegree=4) (AY6:∀ j,(F.coeff j).natDegree<=5)
  (ord:∀ i,AHM (localized (x i) (y i) fc) (k i))
  (ATb:∀ i,∃ a b,a+b=k i/\AVm (localized (x i) (y i) fc) a b≠0)
  (AsU:∀ r,k (reg r)=2) (AsA:∀ r,yN (F.coeff 1) (x (reg r))≠0)
  (AN3:(∑ i,Fintype.card (sS (m i) s q T))+
    (∑ r,Fintype.card (ubo.ATL (m (reg r)) s (br r) J (T+s*H)))+
    Fintype.card (AMF w (W-AAE w F) (s-1) q (T-UT q F) (J-5))<
   Fintype.card (AMF w W s q T J)+
    (∑ i,Fintype.card (sS (m i-k i) (s-1) q (T-H)))):
  ∃ (Q:Nd (Polynomial K')) (E:Finset K'),Q≠0/\Q.natDegree<=J+4*s/\
   E.card<=Fintype.card R'*H/\(∀ j a,((Q.coeff j).coeff a).natDegree<=T+s*H)/\
   Vi Q w+2*extra*AIv.card<=W+s*(WF-(w-1))/\
   (∀ i,ALw (m i) (k i) s<=YJ Q (x i) (y i)+(if i∈AIv then 2*extra else 0))/\
   ∀ z ∉ E,∀ (P:K'[X]) (Az:Finset I'),P.natDegree<=w->ABm (ZG F z) P=0 ->
    (∀ i,i∈Az↔P.eval (x i)=(y i).eval z) ->
    W<(∑ i,if i∈Az then 2*m i else 2*b i) ->
    BCHKSSubstitutionVanish.triEval Q z P=0:=by
 let JB:=W/(w-1)
 have BmV:Fintype.card (Aua Empty s JB T H Empty.elim)=0:=by
  simp only[Aua,Fintype.card_sigma,Fintype.sum_empty]
 have BmU:Fintype.card (AyE Empty s JB T H Empty.elim Empty.elim)=0:=by
  simp only[AyE,Fintype.card_sigma,Fintype.sum_empty]
 have hae:
   (∑ i,Fintype.card (sS (m i) s q T))+
    (∑ r,Fintype.card (ubo.ATL (m (reg r)) s (br r) J (T+s*H)))+
    Fintype.card (Aua Empty s JB T H Empty.elim)+
    Fintype.card (AMF w (W-AAE w F) (s-1) q (T-UT q F) (J-5))<
   Fintype.card (AMF w W s q T J)+
    (∑ i,Fintype.card (sS (m i-k i) (s-1) q (T-H)))+
    Fintype.card (AyE Empty s JB T H Empty.elim Empty.elim):=by
  rw[BmV,BmU,add_zero,add_zero];exact AN3
 obtain ⟨u,v,n,td,pr,re,_⟩:=interpolate hw hs hH (le_refl JB) x y hy k m reg
  (Empty.elim:Empty->I') br Empty.elim fc F heq height ADE slope inv Ai0 total AY6 ord ATb
  Empty.elim Empty.elim Empty.elim (fun x=>x.elim) (fun x=>x.elim)
  (fun x=>x.elim) (fun x=>x.elim) hae
 have deg:=udj.uq4 F (source q T u) s J (AY6 0) Uu.le td
 exact urR hw hs x y reg (Empty.elim:Empty->I')
  AIv extra k m b br Empty.elim Empty.elim cover (fun i hi=>Or.inl (marks i hi))
  fc F heq height ADE slope inv A5d hwf Uu ord AsU AsA
  u v n deg pr re Empty.elim (fun x=>x.elim) (fun x=>x.elim)
private theorem un7 {Kc Kl:I->K} {q:ℕ}
  (f:Model Kc Kl q) (T H:ℕ) (US:∀ i,f.k i<=3):
  (∑ i:I,uc6 q T H (jQ f i) (f.k i))=
   uhE q T H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card
    (Finset.univ.filter fun i:I=>f.k i=2/\i ∉ regular f).card:=by
 let s0:=Finset.univ.filter fun i:I=>f.k i=0
 let s1:=Finset.univ.filter fun i:I=>f.k i=1
 let s2e:=Finset.univ.filter fun i:I=>f.k i=2/\i ∉ regular f
 let s2r:=regular f
 let s3:=Finset.univ.filter fun i:I=>f.k i=3
 have AoV:∀ i:I,
   uc6 q T H (jQ f i) (f.k i)=
    (if i∈s0 then uc6 q T H 7662 0 else 0)+
    (if i∈s1 then uc6 q T H 7662 1 else 0)+
    (if i∈s2e then uc6 q T H 7662 2 else 0)+
    (if i∈s2r then uc6 q T H 8103 2 else 0)+
    (if i∈s3 then uc6 q T H 9435 3 else 0):=by
  intro i;have hk:=US i
  have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=>h (Finset.mem_filter.mp hr).2.1
  interval_cases hki:f.k i
  .have nr:=notreg (by decide);simp[s0,s1,s2e,s2r,s3,hki,nr,jQ]
  .have nr:=notreg (by decide);simp[s0,s1,s2e,s2r,s3,hki,nr,jQ]
  .by_cases hr:i∈regular f<;>simp[s0,s1,s2e,s2r,s3,hki,hr,jQ]
  .have nr:=notreg (by decide);simp[s0,s1,s2e,s2r,s3,hki,nr,jQ]
 simp only[AoV,Finset.sum_add_distrib,<-Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
 rfl
private theorem urQ {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q)
  (US:∀ i,f.k i<=3) (Az:Finset I):
  (f.WF:ℤ)-1048574 -∑ i∈Az,(2*(f.k i:ℤ)-1)=VJ f.WF f.k Az:=by
 have ACa:(∑ i∈Az,(2*(f.k i:ℤ)-1))=
   (((Az.filter fun i=>f.k i=1).card+3*(Az.filter fun i=>f.k i=2).card+
    5*(Az.filter fun i=>3<=f.k i).card:ℕ):ℤ) -
   ((Az.filter fun i=>f.k i=0).card:ℤ):=by
  have term (i:I):(2*(f.k i:ℤ)-1)=(if f.k i=1 then (1:ℤ) else 0)+
    (if f.k i=2 then 3 else 0)+(if 3<=f.k i then 5 else 0) -
    (if f.k i=0 then 1 else 0):=by
   have hk:=US i;interval_cases f.k i<;>norm_num
  simp only[term,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_ite,
   Finset.sum_const_zero,add_zero,sub_zero,Finset.sum_const,nsmul_eq_mul]
  push_cast;ring
 unfold VJ;rw[ACa,show ((wY-1:ℕ):ℤ)=1048574 by decide];ring
private theorem un6 {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q)
  (US:∀ i,f.k i<=3) (ACs:5242874<=f.WF) (ALl:f.WF<=5671550)
  (Az:Finset I) (many:ACO<=Az.card) (ACC:three f ⊆ Az)
  (BJ1:0<=VJ f.WF f.k Az):
  ufJ f<∑ i:I,if i∈Az then 2*jQ f i else 2*ufg f i:=by
 have hsite (i:I):
   (if i∈Az then 2*jQ f i else 2*ufg f i)=
    (if i∈Az then 15324 else 0)+(if i∈regular f then 882 else 0)+
    (if i∈three f then 3546 else 0):=by
  have hk:=US i
  have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=>h (Finset.mem_filter.mp hr).2.1
  by_cases hA:i∈Az
  .interval_cases hki:f.k i
   .have nr:=notreg (by decide);simp[hA,hki,nr,three,jQ]
   .have nr:=notreg (by decide);simp[hA,hki,nr,three,jQ]
   .by_cases hr:i∈regular f<;>simp[hA,hki,hr,three,jQ]
   .have nr:=notreg (by decide);simp[hA,hki,nr,three,jQ]
  .have nt:i ∉ three f:=fun ht=>hA (ACC ht)
   by_cases hr:i∈regular f<;>simp[hA,hr,nt,ufg]
 have ACa:((∑ i:I,if i∈Az then 2*jQ f i else 2*ufg f i:ℕ):ℤ)=
   15324*(Az.card:ℤ)+882*((regular f).card:ℤ)+3546*((three f).card:ℤ):=by
  simp only[hsite,Finset.sum_add_distrib,Finset.sum_ite_mem,Finset.univ_inter,
   Finset.sum_const,smul_eq_mul];push_cast;ring
 have hW:(ufJ f:ℤ)=
   15324*ACO-1+882*((regular f).card:ℤ)+3546*((three f).card:ℤ):=by
  unfold ufJ ACO;omega
 apply Int.ofNat_lt.mp;rw[ACa,hW]
 have hA:(1476660:ℤ)<=(Az.card:ℤ):=by exact_mod_cast many
 have Ciw:(ACO:ℤ)=1476660:=rfl
 rw[Ciw];omega
private theorem usE (wf nr Lc:ℕ) (CjP:5242874<=wf) (CjO:wf<=5671550)
  (hnr:2097152-245000-289412<=nr):
  let W:=15324*1476660+882*nr+0*235680+3546*Lc-0*(wf-5242874)-1
  1048575*22893<=W/\1048575*22888<=W-wf/\wf<=W:=by
 dsimp only;omega
private theorem usF (wf nr Lc Wq:ℕ) (CjP:5242874<=wf) (CjO:wf<=5671550)
  (EZt:Lc<=96471)
  (hwt:Wq+882*nr<=
   (15324*1476660+882*nr+0*235680+3546*Lc-0*(wf-5242874)-1)+
    4023*(wf-1048574)):
  Wq<=41568656453:=by
 omega
theorem usB {Kc Kl:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model Kc Kl q) (ACs:5242874<=f.WF) (ALl:f.WF<=5671550)
  (height:UT q f.F<=42*q) (US:∀ i,f.k i<=3)
  (h3:count f.k 3<=f.WF-5242874)
  (EOP:count f.k 0+count f.k 1<=245000+2*count f.k 3)
  (BdH:(Finset.univ.filter fun i:I=>f.k i=2/\i ∉ regular f).card+
   3*(three f).card<=289412)
  (A9d:(three f).card<=96471)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (deg:∀ z∈S,(P z).natDegree<=wY)
  (van:∀ z∈S,ABm (ZG f.F z) (P z)=0)
  (many:∀ z∈S,ACO<=(Az z).card)
  (agree:∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=Kc i+z^q*Kl i)
  (ACC:∀ z∈S,three f ⊆ Az z)
  (BJ1:∀ z∈S,0<=VJ f.WF f.k (Az z))
  (BbC:∀ z∈S,VJ f.WF f.k (Az z)<=82994):
  uj2 Kc Kl q S P Az \/
   (1000*(f.WF-5242874)+1275*(2*count f.k 0+count f.k 1)<=317986000+1200*count f.k 3):=by
 let AVE:=Finset.univ.filter fun i:I=>f.k i=2/\i ∉ regular f
 have BGV:(three f).card=count f.k 3:=rfl
 have AoV:count f.k 0+count f.k 1+count f.k 3+(regular f).card+AVE.card=2097152:=by
  have hp:∀ i:I,
    (if f.k i=0 then 1 else 0)+(if f.k i=1 then 1 else 0)+
    (if f.k i=3 then 1 else 0)+(if i∈regular f then 1 else 0)+
    (if f.k i=2/\i ∉ regular f then 1 else 0)=1:=by
   intro i;have hk:=US i
   have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=>h (Finset.mem_filter.mp hr).2.1
   interval_cases hki:f.k i
   .simp[notreg (by decide)]
   .simp[notreg (by decide)]
   .by_cases hr:i∈regular f<;>simp[hr]
   .simp[notreg (by decide)]
  have hs:=Finset.sum_congr (s₁:=Finset.univ) rfl (fun i (_:i∈Finset.univ)=>hp i)
  simp only[Finset.sum_add_distrib,Finset.sum_ite,Finset.sum_const_zero,add_zero,
   Finset.sum_const,smul_eq_mul,mul_one,Finset.card_univ,BinaryLargeGap.AsL] at hs
  have BLY:(Finset.univ.filter fun i:I=>i∈regular f)=regular f:=by ext i;simp
  rw[BLY] at hs;exact hs
 by_cases A4y:ulO q (f.WF-5242874:ℕ) (count f.k 0) (count f.k 1) (count f.k 3) AVE.card
 .left
  let H:=UT q f.F
  let T:=452577550*q
  let W:=ufJ f
  have BHB:(W:ℤ)=
    15324*ACO-1+882*((regular f).card:ℤ)+
    0*(235680-((f.WF-5242874:ℕ):ℤ))+3546*(count f.k 3:ℤ):=by
   dsimp only[W,ufJ,ACO];rw[BGV];omega
  have Bo8:((f.WF-5242874:ℕ):ℤ)+5242874=(f.WF:ℤ):=by omega
  have hp0:0<ueB q W f.WF 0 (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card AVE.card:=by
   have he:=unk q hq false (f.WF-5242874:ℕ) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card AVE.card AoV
   rw[ite_eq_right Bool.false_ne_true,<-BHB,zero_mul,Bo8] at he
   exact he.symm ▸ A4y.1
  have hp1:0<ueB q W f.WF (42*q) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card AVE.card:=by
   have he:=unk q hq true (f.WF-5242874:ℕ) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card AVE.card AoV
   rw[ite_eq_left rfl,<-BHB,Bo8] at he
   exact he.symm ▸ A4y.2
  have AGG:0<ueB q W f.WF H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card AVE.card:=
   usC q W f.WF H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card AVE.card
    (by rcases hq with rfl | rfl<;>decide) height hp0 hp1
  have hT:H<=T:=height.trans (Nat.mul_le_mul_right q (by decide))
  have EXe:AVE.card+3*count f.k 3<=289412:=by rw[<-BGV];exact BdH
  have ByC:2097152-245000-289412<=(regular f).card:=by omega
  obtain ⟨hsr,hcr,hWle⟩:=usE f.WF (regular f).card (three f).card ACs ALl ByC
  have hrt:q*22893<=T+1:=by rcases hq with rfl | rfl<;>decide
  have hrc:q*22888<=T-H+1:=by rcases hq with rfl | rfl<;>omega
  have AxE (i:I):
    uc6 q T H (jQ f i) (f.k i)=
     (Fintype.card (sS (jQ f i) 4023 q T):ℤ) -
      Fintype.card (sS (jQ f i-f.k i) 4022 q (T-H)):=by
   have hd:jQ f i<=9435:=by unfold jQ;split_ifs<;>omega
   have hr1:q*(4023+2*jQ f i)<=T+1:=by rcases hq with rfl | rfl<;>omega
   have hr2:q*(4022+2*(jQ f i-f.k i))<=T-H+1:=by
    have:=Nat.sub_le (jQ f i) (f.k i)
    rcases hq with rfl | rfl<;>omega
   have a:=udb (jQ f i) 4023 q T hr1
   have b:=udb (jQ f i-f.k i) 4022 q (T-H) hr2
   unfold uc6;zify [hT] at a b;linarith only[a,b]
  have BPj:=(uki wY W 4023 q T 22893 (by decide) hsr).1
  have BY0:=(uki wY (W-f.WF) 4022 q (T-H) 22888 (by decide) hcr).2
  have hse:=un8 W q T hsr hrt
  have hce:=un5 W f.WF q T H hWle hT hcr hrc
  let R:=↥(regular f)
  have BO6:Fintype.card R=(regular f).card:=Fintype.card_coe _
  have hRdepth (r:R):jQ f r.val=8103:=by
   have hr:=(Finset.mem_filter.mp r.property).2.1
   simp[jQ,hr,r.property]
  have B4t:
    (∑ r:R,Fintype.card (ubo.ATL (jQ f r.val) 4023 441 22893 (T+4023*H)))=
     (regular f).card*(AEF 8103 4023 441 22893*(T+4023*H+1)):=by
   exact G1o 8103 4023 441 22893 (T+4023*H) (by decide)
    (by decide) _ (fun r:R=>jQ f r.val) BO6 hRdepth
  have A5i:
    (∑ i:I,Fintype.card (sS (jQ f i) 4023 q T))+
     (∑ r:R,Fintype.card (ubo.ATL (jQ f r.val) 4023 441 22893 (T+4023*H)))+
     Fintype.card (AMF wY (W-AAE wY f.F) 4022 q (T-UT q f.F) (22893-5))<
    Fintype.card (AMF wY W 4023 q T 22893)+
     (∑ i:I,Fintype.card (sS (jQ f i-f.k i) 4022 q (T-H))):=by
   rw[B4t,f.fw]
   have ASi:
     (AUh wY (W-f.WF) 4022 q (T-H) 22888 2:ℤ)+
      2*((∑ i:I,uc6 q T H (jQ f i) (f.k i))+
      ((regular f).card:ℤ)*(AEF 8103 4023 441 22893:ℤ)*((T:ℤ)+4023*H+1))<
     (AUh wY W 4023 q T 22893 1:ℤ):=by
    rw[un7 f T H US]
    change (AUh 1048575 (W-f.WF) 4022 q (T-H) 22888 2:ℤ)+_<
     (AUh 1048575 W 4023 q T 22893 1:ℤ)
    rw[hse,hce]
    unfold ueB at AGG
    dsimp only[T,H,W,AVE] at AGG ⊢
    linarith only[AGG]
   simp only[AxE,Finset.sum_sub_distrib,<-Nat.cast_sum] at ASi
   have BHC:(((regular f).card*(AEF 8103 4023 441 22893*(T+4023*H+1)):ℕ):ℤ)=
     ((regular f).card:ℤ)*(AEF 8103 4023 441 22893:ℤ)*((T:ℤ)+4023*H+1):=by
    push_cast;ring
   have h1:2*(Fintype.card (AMF wY (W-f.WF) 4022 q (T-H) 22888):ℤ)<=
     (AUh wY (W-f.WF) 4022 q (T-H) 22888 2:ℤ):=by exact_mod_cast BY0
   have h2:(AUh wY W 4023 q T 22893 1:ℤ)<=
     2*(Fintype.card (AMF wY W 4023 q T 22893):ℤ):=by exact_mod_cast BPj
   zify at*;linarith only[ASi,BHC,h1,h2]
  obtain ⟨Q,E,qn,qd,ZJ,BCL,wt,ord,roots⟩:=usG
   (w:=wY) (W:=W) (WF:=f.WF) (s:=4023) (q:=q) (T:=T) (H:=H) (J:=22893)
   (by decide) (by decide) hT BinaryIRSProfile.domain (Tg Kc Kl q)
   (ubx.ugF Kc Kl q) f.k (jQ f) (ufg f)
   (Subtype.val:R->I) (fun _=>441) (regular f) 441
   (fun i hi=>⟨⟨i,hi⟩,rfl,rfl⟩)
   (fun i hi=>by
    by_cases hr:i∈regular f
    .exact ⟨⟨i,hr⟩,rfl,by simp[ufg,hr]⟩
    .exact (hi (by simp[ufg,hr])).elim)
   f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.fw.le f.lower f.BCh
   (urD f.F f.slope (f.degree 0) f.Uu) f.Uu f.degree f.ord f.ATb
   (fun r=>(Finset.mem_filter.mp r.property).2.1)
   (fun r=>(Finset.mem_filter.mp r.property).2.2) A5i
  have B5C:E.card<=2097152*(42*q):=by
   have Bdq:Fintype.card R<=2097152:=by
    rw[BO6];exact (Finset.card_le_univ _).trans (le_of_eq BinaryLargeGap.AsL)
   exact ZJ.trans (Nat.mul_le_mul Bdq height)
  have Bhh:∀ j a,((Q.coeff j).coeff a).natDegree<=452746516*q:=by
   intro j a
   have:T+4023*H<=452746516*q:=by dsimp only[T,H];omega
   exact (BCL j a).trans this
  have Bhi:Vi Q wY<=41568656453:=by
   have h1:Vi Q wY+882*(regular f).card<=
     W+4023*(f.WF-1048574):=by simpa only [show wY-1=1048574 by decide] using wt
   exact usF f.WF (regular f).card (three f).card (Vi Q wY) ACs ALl A9d h1
  have Bhg:∀ z∈S,z ∉ E->BCHKSSubstitutionVanish.triEval Q z (P z)=0:=by
   intro z hz he
   exact roots z he (P z) (Az z) (deg z hz) (van z hz)
    (fun i=>by rw[udz];exact agree z hz i)
    (un6 f US ACs ALl (Az z) (many z hz) (ACC z hz) (BJ1 z hz))
  have BiU:∀ z∈S,(Vi Q wY:ℤ) -
    (∑ i∈Az z,(YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i):ℤ))+
    2*(7662:ℤ)*((Az z).card-(ACO:ℤ))<=333884862:=by
   intro z hz
   have hsite (i:I):
     (15324:ℤ)+4023*ucU.charge (f.k i)+
      (if i∈three f then (3546:ℤ) else 0)<=
      YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i):=by
    have o:=ord i;have hk:=US i
    have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=>h (Finset.mem_filter.mp hr).2.1
    unfold ALw jQ at o;unfold ucU.charge
    rw[min_eq_left hk]
    interval_cases h:f.k i
    .have nr:=notreg (by decide);simp[h,nr,three] at o ⊢;omega
    .have nr:=notreg (by decide);simp[h,nr,three] at o ⊢;omega
    .by_cases hr:i∈regular f<;>simp[h,hr,three] at o ⊢<;>omega
    .have nr:=notreg (by decide);simp[h,nr,three] at o ⊢;omega
   have A02:=Finset.sum_le_sum (fun i (_:i∈Az z)=>hsite i)
   rw[Finset.sum_add_distrib,Finset.sum_add_distrib,<-Finset.sum_filter,
    Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr (ACC z hz),
    Finset.sum_const,Finset.sum_const,<-Finset.mul_sum] at A02
   simp only[nsmul_eq_mul] at A02
   have hcg:=urQ f US (Az z)
   have hgg:=BbC z hz
   rw[<-hcg] at hgg
   have hfl:wY-1<=f.WF:=f.lower
   have BbD:(Vi Q wY:ℤ)+882*((regular f).card:ℤ)<=
     (15324*ACO-1+882*((regular f).card:ℤ)+
      0*(235680-((f.WF-5242874:ℕ):ℤ))+3546*((three f).card:ℤ))+
     4023*((f.WF:ℤ)-1048574):=by
    have:=Int.ofNat_le.mpr wt
    push_cast [Nat.cast_sub hfl] at this
    rw[BHB,<-BGV,show ((wY-1:ℕ):ℤ)=1048574 by decide] at this
    linarith only[this]
   have hce:(∑ i∈Az z,ucU.charge (f.k i))=∑ i∈Az z,(2*(f.k i:ℤ)-1):=
    Finset.sum_congr rfl fun i _=>by unfold ucU.charge;rw[min_eq_left (US i)]
   rw[hce] at A02
   push_cast at A02 hgg ⊢
   change _<=(333884862:ℤ)
   dsimp only[ACO] at BbD ⊢
   linarith only[BbD,A02,hgg]
  exact ⟨Q,E,qn,qd.trans (by decide),B5C,Bhh,Bhi,Bhg,BiU⟩
 .right
  exact usD q hq (f.WF-5242874) (count f.k 0) (count f.k 1) (count f.k 3) AVE.card h3 A9d A4y
end Wr72
end ProximityPrize.SubmissionBinaryLower.ueX
end ProofsGateWr72
