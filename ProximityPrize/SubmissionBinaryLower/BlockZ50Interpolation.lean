import ProximityPrize.SubmissionBinaryLower.BlockCrossExtraMoments501
import ProximityPrize.SubmissionBinaryLower.TailCapture49
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower.uAC1
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY LY)
open ubi ubw ucq ucZ
open ucK uck ucz udC ueF ueS
open ucb udR ucF uby
open uda ubY udo
open udH (udb AEF AOD)
open ucF (MG)
open udj (regular three)
open ueK (yY)
open ucg (count ueQ)
open ubx (A Tg)
open udD (VJ)
open ucu (VF sK)
open ucV (yN YJ)
open ucT.Weighted (Vi)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private def SI:UgZCore.SG:=
  ⟨7200,3140,1440,1800,1,20857,33417,36127340643,261179983,578419823,578551703,5936200000000000000,true,344120577360,3,
   ⟨true,933,11116034836,208,144,427941,10258450342,21372388026,0,0⟩,⟨true,933,11116034836,208,144,427941,10258450342,37616668364,0,0⟩,
   65504549,785939952432,5162321710,824116882795616000,12434617971525754095810,121400518977546933355,115776678953980,8106135048510,
   65471133,785375341078,5157391910,823524845530285783,12423166158964337511808,121260250989591840955,115642908834120,8095815334890,
   132480124410,785540294457045,132445956980,785286284925265,132405676410,784960821845835,132520422521,785865951651615,132405676410,784960821845835,197017022730,1354448012902965,196865927479,1353075606610967,215186291310,1530375271154445,214973884607,1528358784735943⟩
abbrev AA7:=SI.AA7
abbrev ACW:=SI.ACW
abbrev udx:=SI.udx
private theorem ASK:UgZCore.Cert SI:=
  ⟨ufc,ufa,(by decide+kernel),(by decide+kernel),(.inr (by decide+kernel)),by decide+kernel,RVc,RVb,Mq5,RVe,Mq5,RV6,RV5,RV8,RV7⟩
private theorem _aw:SI.checkAW 25162654275 3140 25157411400 3139 27303701759 (-2880) 720 (-2878)=true:=by decide+kernel
private theorem AKD:SI.checkRM 1 5 0 (-11225767808329059908768) 37869015524243849 93187828332255082 46590319241180282 (-43422067331201648) 3906469984768 (-2851386065194890)=true:=by decide+kernel
private theorem AKE:SI.checkRM 1 42 0 (-11226384841765538314204) 37869013101811928 93188348125288328 46590842014975708 (-43418933849897200) 4428510692904 (-2851576888695560)=true:=by decide+kernel
private theorem AKF:SI.checkRM 1 42 37 (-11227175655781276696314) 37868822278311258 93188873444776328 46591367334463708 (-43419065179769200) 4953465375704 (-2851195059291620)=true:=by decide+kernel
private theorem AKG:SI.checkRM 2 10 0 (-22451535597252142005964) 75738030983016565 186375656503400442 93180638401811982 (-86844134587332072) 7812939962908 (-5702772125459980)=true:=by decide+kernel
private theorem AKH:SI.checkRM 2 84 0 (-22452769664125098816836) 75738026138152723 186376696089466934 93181683949402834 (-86837867624723176) 8857021379180 (-5703153772461320)=true:=by decide+kernel
private theorem AKI:SI.checkRM 2 84 74 (-22454351292156575581056) 75737644491151383 186377746728442934 93182734588378834 (-86838130284467176) 9906930744780 (-5702390113653440)=true:=by decide+kernel
theorem AQ4 (q:ℕ) (hq:q=1\/q=2) (t n₀ LG Lc E MW:ℤ)
  (Sf:0<=n₀) (TI:0<=LG) (hv:0<=Lc) (he:0<=E) (hz:0<=MW)
  (Sk:t+2*(n₀+LG)<=531402) (ec:E+3*Lc<=289412)
  (Rl:1000*t+1317*(n₀+LG)<=322680000+1145*Lc) (upper:t<=428676) (ht:MW<=t)
  (row:296483*1000000<=1000000*t+2460846*n₀+1230349*LG-1146553*Lc-75293*MW+144*E):
  udx q t n₀ LG Lc E MW:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 . apply UgZCore.AVy _aw;linarith only[Sf,TI,hv,he,hz,ec,Rl,upper,ht,Sk]
 . apply UgZCore.AVz _aw;linarith only[Sf,TI,hv,he,hz,ec,Rl,upper,ht,Sk]
 . rcases hq with rfl | rfl
   . rw [UgZCore.UH AKD];linarith only[row,Sf,TI,hv,he,hz,ec,ht,upper,Rl]
   . rw [UgZCore.UH AKG];linarith only[row,Sf,TI,hv,he,hz,ec,ht,upper,Rl]
 . rcases hq with rfl | rfl
   . rw [UgZCore.UH AKE];linarith only[row,Sf,TI,hv,he,hz,ec,ht,upper,Rl]
   . rw [UgZCore.UH AKH];linarith only[row,Sf,TI,hv,he,hz,ec,ht,upper,Rl]
 . rcases hq with rfl | rfl
   . rw [UgZCore.UH AKF];linarith only[row,Sf,TI,hv,he,hz,ec,ht,upper,Rl]
   . rw [UgZCore.UH AKI];linarith only[row,Sf,TI,hv,he,hz,ec,ht,upper,Rl]
theorem ugZ {Kc Kl:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model Kc Kl q) (Wv:ANY f)
  (US:∀ i,f.k i<=3) (hi:f.WF<=5671550) (n3:(three f).card<=96471)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native:∀ z∈S,Nonempty (yK f z (P z) (Az z)))
  (O1:∀ z∈S,VJ f.WF f.k (Az z)<82995)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (VF f) d.natDegree):
  AFe Kc Kl q S P Az (5936200000000000000*q+2097152*(42*q)):=UgZ7VCore.ugZ ASK rfl rfl hq f Wv US hi n3 d red S P Az native O1 pass
end ProximityPrize.SubmissionBinaryLower.uAC1
namespace ProximityPrize.SubmissionBinaryLower.uda
open Polynomial ubi ubw ucq
open uck uf8 ucK ucz
open uoH ueF
open udC hiding Aux
open ug8 ukL umH urJ
open ucV uf4 udR ucF uby
open udH (Eqd)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 5500
variable {K:Type} [Field K] [CharP K 2] {I R B:Type*} [Fintype I] [Fintype R] [Fintype B]
theorem SMf {w W WF s q T H J JB:ℕ}
  (hw:1<w) (hs:1<=s) (hH:H<=T) (hJB:W/(w-1)<=JB\/J+s<=JB)
  (x:I->K) (y:I->K[X]) (hy:∀ i,(y i).natDegree<=q)
  (orders AJg:I->ℕ) (reg:R->I) (KG:B->I) (AJv regularPrimary:R->ℕ) (AWH:B->ℕ)
  (fc:UK w WF 1->K[X]) (F:Wa (Polynomial K))
  (heq:F=∑ e,cC (fc e)*ucS e.1) (height:UT q F<=H)
  (ADE:Irreducible F) (slope:F.natDegree=1) (inv:ADM F=0)
  (Ai0:Irreducible (AZy F))
  (d:K[X][X]) (dn:d≠0) (dp:(line d d.derivative).IsPrimitive)
  (Kw:(BAr (A3Q d) F).natDegree=4)
  (AY6:∀ j,(F.coeff j).natDegree<=5)
  (ord:∀ i,AHM (localized (x i) (y i) fc) (orders i))
  (ATb:∀ i,∃ a b,a+b=orders i/\AVm (localized (x i) (y i) fc) a b≠0)
  (a L:B->AEG K) (db:B->ℕ)
  (hd:∀ i,db i<=JB) (A6n:∀ i,L i≠0)
  (ha:∀ i,Bounds (a i) 0 5 0) (hL:∀ i,Bounds (L i) 0 (db i) H)
  (lY:∀j,yN (F.coeff 1) (x (KG j))=0)
  {A:Type*} [Fintype A] (K2:Ajn K w W s q T→ₗ[K] (A ->K))
  (AN3:(∑ i,Fintype.card (sS (AJg i) s q T))+
    (∑ r,Fintype.card (ubo.ARz (regularPrimary r) s (AJv r) J q (T+s*H)))+
    Fintype.card (ud2 B s JB T H AWH)+Fintype.card A+
    Fintype.card (AJh w (W-AAE w F) (s-1) q (T-UT q F) (J-4) d.natDegree (AND d))<
   Fintype.card (AJh w W s q T J d.natDegree (AND d))+
    (∑ i,Fintype.card (sS (AJg i-orders i) (s-1) q (T-H)))+
    Fintype.card (ud7 B s JB T H AWH db)):
  ∃ (u:Ajn K w W s q T) (v:Aux K AJg orders s 1 q T H),K2 u=0/\
   resultant F (source q T u) 1 s≠0/\(BAr (A3Q d) (source q T u)).natDegree<=J/\
   (∀ i,AHM (localized (x i) (y i) (decode (width q T) u)-
    localized (x i) (y i) fc*Ayv (decode (A4u q (T-H)) (v i))) (AJg i))/\
   (∀ r:R,∀ l<AJv r,∀ j,2*regularPrimary r+3*s<=2*l+j ->j<=J+4*s ->
    ((ubo.phi F (x (reg r)) (y (reg r)) u).coeff j).coeff (2*l)=0)/\
   (∀ r:B,BW5 (localized (x (KG r)) (y (KG r)) fc) (a r) (L r) (AWH r)
    (A4t (x (KG r)) (y (KG r)) u)):=by
 classical
 let U:=AJh w W s q T J d.natDegree (AND d)->K
 let V:=Aux K AJg orders s 1 q T H
 let C:=ud7 B s JB T H AWH db->K
 let bx:=x ∘ KG
 let byv:=y ∘ KG
 let bf (r:B):=localized (bx r) (byv r) fc
 let At7:(U×V)→ₗ[K](Ajn K w W s q T×V):=
  ((BJn d w W s q T J).comp (LinearMap.fst K U V)).prod (LinearMap.snd K U V)
 let BAt:=(BJn d w W s q T J).comp
  ((LinearMap.fst K U V).comp (LinearMap.fst K (U×V) C))
 let CWS:=(ABd AJg orders x y fc).comp
  (At7.comp (LinearMap.fst K (U×V) C))
 let Boy:((U×V)×C)→ₗ[K]((r:R)->ubo.ARz (regularPrimary r) s (AJv r) J q (T+s*H)->K):=
  LinearMap.pi (fun i=>
   (ubo.Dtj F (x (reg i)) (y (reg i)) (regularPrimary i) (AJv i) J (T+s*H)).comp BAt)
 let zread (i:B):C→ₗ[K] ut0 K s JB T H (db i) (AWH i):=
  LinearMap.pi fun j=>LinearMap.pi fun t=>LinearMap.proj ⟨i,j,t⟩
 let btests (i:B):((U×V)×C)→ₗ[K] EsU K s JB T H (AWH i):=
  (ug8.urh (bf i) (a i) (L i) (A4t (bx i) (byv i))).comp
   (BAt.prod ((zread i).comp (LinearMap.snd K (U×V) C)))
 let BDt:((U×V)×C)→ₗ[K](ud2 B s JB T H AWH->K):=
  LinearMap.pi fun r=>(LinearMap.proj r.2.2).comp ((LinearMap.proj r.2.1).comp (btests r.1))
 let rows:=(CWS.prod (Boy.prod BDt)).prod (K2.comp BAt)
 have bz (uvz:(U×V)×C) (h:BDt uvz=0) (i:B):btests i uvz=0:=by
  funext j t
  exact congrFun h ⟨i,j,t⟩
 let out:=(LinearMap.fst K U V).comp (LinearMap.fst K (U×V) C)
 have hw0:0<w:=by omega
 have hfc:=heq ▸ height
 have hf r j:Bounds ((bf r).coeff (j+1)) (2*(j+1)) 5 H:=
  umH.Sharp.FW3 (by omega) _ _ (hy (KG r)) fc F heq height AY6 slope (lY r) j
 have unique:∀ u,rows u=0 ->out u=0 ->u=0:=by
  rintro ⟨⟨u,v⟩,z⟩ both eu
  have eq:=congrArg Prod.fst both
  have p:ABd AJg orders x y fc (BJn d w W s q T J u,v)=0:=
   congrArg Prod.fst eq
  change u=0 at eu
  have uu:BJn d w W s q T J u=0:=by rw[eu,map_zero]
  have vz:v=0:=D0n AJg orders x y fc hw0 hs hH hy hfc ord ATb
   (BJn d w W s q T J u,v) p uu
  have ez:BDt ((u,v),z)=0:=congrArg (fun p=>p.2.2) eq
  have zz:z=0:=by
   funext ⟨i,j,t⟩
   let g:=A4t (w:=w) (W:=W) (s:=s) (q:=q) (T:=T) (bx i) (byv i)
   have e:BAt ((u,v),z)=0:=uu
   have et:=bz ((u,v),z) ez i
   change ug8.urh (bf i) (a i) (L i) g
    (BAt ((u,v),z),zread i z)=0 at et
   rw[e] at et
   have hG (j:ℕ):Bounds ((g 0).coeff j) (s+2*j) JB T:=by
    simp only[map_zero,coeff_zero]
    exact (B5D _ _ _ _).mp (Submodule.zero_mem _)
   have h:=ug8.FW4 (bf i) (a i) (L i) g (0,zread i z)
    hH (hd i) (A6n i) (hf i) (ha i) (hL i) hG et g.map_zero
   exact congrFun (congrFun h j) t
  simp[eu,vz,zz]
 have sz:
   Module.finrank K ((Rows K AJg s q T ×
    (((r:R)->ubo.ARz (regularPrimary r) s (AJv r) J q (T+s*H)->K)×(ud2 B s JB T H AWH->K))) × (A ->K))+
    Module.finrank K (AJh w (W-AAE w F) (s-1) q (T-UT q F)
     (J-4) d.natDegree (AND d)->K)<Module.finrank K ((U×V)×C):=by
  simp only[Rows,U,V,C,Aux,Module.finrank_prod,Module.finrank_pi,Module.finrank_pi_fintype,
   Finset.card_univ,nsmul_eq_mul]
  simpa only [Nat.add_assoc,Nat.cast_id] using AN3
 obtain ⟨co,inj⟩:=FWx dn dp w W s q T J hw F ADE.ne_zero slope inv Kw
 obtain ⟨⟨⟨u,v⟩,z⟩,both,notBad⟩:=FWt rows out _ co inj unique sz
 let U':=BJn d w W s q T J u
 have zero:=congrArg Prod.fst both
 have hp:ABd AJg orders x y fc (U',v)=0:=congrArg Prod.fst zero
 have proper:=FWy dn dp w W s q T J hw F ADE Ai0 slope inv u notBad
 have Bbg:=(u4c dn dp w W s q T J hw u).2.2.2.2
 have r:=u8S dn dp w W s q T J hw u
 refine ⟨U',v,congrArg Prod.snd both,r.symm ▸ proper,r.symm ▸ Bbg,?_,?_,?_⟩
 .exact uyy AJg orders x y fc hw0 hs hH hy hfc (U',v) hp
 .have er:Boy ((u,v),z)=0:=congrArg (fun p=>p.2.1) zero
  intro i l hl j lo hi
  have eo:ubo.Dtj F (x (reg i)) (y (reg i)) (regularPrimary i) (AJv i) J (T+s*H) U'=0:=
   congrFun er i
  exact ubo.GBp F (x (reg i)) (y (reg i)) (regularPrimary i) (AJv i) J H hw0
   (hy (reg i)) height U' eo l j hl lo hi
 .have eb:BDt ((u,v),z)=0:=congrArg (fun p=>p.2.2) zero
  intro i
  have e:=bz ((u,v),z) eb i
  let g:=A4t (w:=w) (W:=W) (s:=s) (q:=q) (T:=T) (bx i) (byv i)
  change ug8.urh (bf i) (a i) (L i) g (U',zread i z)=0 at e
  have gr j:Bounds ((g U').coeff j) (s+2*j) JB T:=by
   rcases hJB with h | h
   .exact (GBc hw (bx i) (byv i) (hy (KG i)) U' j).mono le_rfl h le_rfl
   .exact (HDN dn dp hw (bx i) (byv i) (hy (KG i)) u j).mono le_rfl h le_rfl
  exact ug8.GBQ (bf i) (a i) (L i) g (U',zread i z)
   hH (hd i) (hf i) (ha i) (hL i) gr e
