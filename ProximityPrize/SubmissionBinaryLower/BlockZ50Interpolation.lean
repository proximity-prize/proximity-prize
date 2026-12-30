import ProximityPrize.SubmissionBinaryLower.BlockCrossExtraMoments501
import ProximityPrize.SubmissionBinaryLower.TailCapture49
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower.uAC1
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY Ndom)
open ubi ubw ucq ucZ
open ucK uck ucz udC ueF ueS
open ucb udR ucF uby
open uda ubY udo
open udH (udb feeRows diagonalTop)
open ucF (cut)
open udj (regular three)
open ueK (exceptional)
open ucg (count ueQ)
open ubx (A linePow)
open udD (G_val)
open ucu (exceptionalCount nativeExceptional)
open ucV (evalXAt lineOrd)
open ucT.Weighted (ubm)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private def _cfg:UgZCore.Cfg :=
  ⟨7200,3140,1440,1800,1,20857,33417,36127215043,262140824,576314700,576446580,0x52619e72dbac8000,false,0,3,
   ⟨true,1002,11223957504,206,135,427950,10295903155,21517763507,0,0⟩,⟨true,1002,11223957504,206,135,427950,10295903155,37888692919,0,0⟩,
   65504549,785939952432,5162321710,0xb6fd9f0446f5700,0x2a214fd5bac50e908c2,0x694c548cd74c0d46b,0x694c5bd283fc,8106135048510,
   65471133,785375341078,5157391910,0xb6dbf7bd98a86d7,0x2a1761058d2a3518d80,0x692d2f3cf8954c8bb,0x692d36807948,8095815334890,
   132480124410,785540294457045,132445956980,785286284925265,132405676410,784960821845835,132520422521,785865951651615,132405676410,784960821845835,197017022730,0x4cfdd00ad0235,196865927479,0x4ce9d76e2e417,215186291310,0x56fde4269030d,214973884607,0x56e08c2741ac7⟩
abbrev affineWeight:=_cfg.affineWeight
abbrev rawMargin:=_cfg.rawMargin
abbrev udx:=_cfg.udx
private lemma _cert:UgZCore.Cert _cfg :=
  ⟨ufc,ufa,(by decide +kernel),(by decide +kernel),(.inl rfl),by decide +kernel,uA7V,uA7U,uA7T,uA7X,uA7T,uA8F,uA8E,uA8J,uA8I⟩
private lemma _aw : _cfg.checkAW 25162654275 3140 25157411400 3139 27303701759 (-2880) 720 (-2878) = true:=by decide +kernel
private lemma _rm10 : _cfg.checkRM 1 5 0 (-0x25e69eb4a5a9ca672c4) 0x860c516cca9b12 92849360792103996 0xa4ec0e68a2dfa8 (-0x99b3c872557be8) 4580758384244 (-0xa17e1c657cb72) = true:=by decide +kernel
private lemma _rm11 : _cfg.checkRM 1 42 0 (-0x25e727b6efec87bee00) 0x860c50dc673a61 92849880585137242 0xa4ec882061f20a (-0x99b0eee04b3a68) 5102799092380 (-0xa180e344f56f0) = true:=by decide +kernel
private lemma _rm12 : _cfg.checkRM 1 42 37 (-0x25e7d74f82713f8751e) 0x860c246e6faee3 92850405904625242 0xa4ed026fdd340a (-0x99b10d742a0ae8) 5627753775180 (-0xa17b54d8101cc) = true:=by decide +kernel
private lemma _rm20 : _cfg.checkRM 2 10 0 (-0x4bcd3d6830eeae2eb14) 75462381407187847 0x293bc00d5ab019e 92842885538950250 (-86526689784461528) 9161516761860 (-5682016454729180) = true:=by decide +kernel
private lemma _rm21 : _cfg.checkRM 2 84 0 (-0x4bce4f6cc57428de18c) 75462376562324005 0x293bcf2e1d381da 92843931086541102 (-86520422821852632) 0x9482d0ddb54 (-5682398101730520) = true:=by decide +kernel
private lemma _rm22 : _cfg.checkRM 2 84 74 (-0x4bcfae9dea7d986efc8) 75461994915322665 0x293bde780ca05da 92844981725517102 (-86520685481596632) 0xa3ca08766b4 (-5681634442922640) = true:=by decide +kernel
lemma cross_pass (q:ℕ)(j:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)(b:0<=n₀)(c:0<=n₁)(g:0<=n₃)(e:0<=E)(h:0<=tau)(k:t+2*(n₀+n₁)<=531401)(d:E+3*n₃<=289412)(a:1000*t+1317*(n₀+n₁)<=322680000+1145*n₃)(upper:t<=428636)(f:tau<=t)(i:296514*1000000<=1000000*t+2460846*n₀+1230349*n₁-1146553*n₃-75293*tau+144*E):
  udx q t n₀ n₁ n₃ E tau:=by refine ⟨?_,?_,?_,?_,?_⟩;{apply UgZCore.aw1_of_check _aw;linarith only[b,c,g,e,h,d,a,upper,f,k]};{apply UgZCore.aw2_of_check _aw;linarith only[b,c,g,e,h,d,a,upper,f,k]};{rcases j with rfl | rfl;{rw[UgZCore.rawMargin_of_check _rm10];linarith only[i,b,c,g,e,h,d,f,upper,a]};{rw[UgZCore.rawMargin_of_check _rm20];linarith only[i,b,c,g,e,h,d,f,upper,a]}};{rcases j with rfl | rfl;{rw[UgZCore.rawMargin_of_check _rm11];linarith only[i,b,c,g,e,h,d,f,upper,a]};{rw[UgZCore.rawMargin_of_check _rm21];linarith only[i,b,c,g,e,h,d,f,upper,a]}};{rcases j with rfl | rfl;{rw[UgZCore.rawMargin_of_check _rm12];linarith only[i,b,c,g,e,h,d,f,upper,a]};{rw[UgZCore.rawMargin_of_check _rm22];linarith only[i,b,c,g,e,h,d,f,upper,a]}}
lemma ugZ {u₀ u₁:I->K} {q:ℕ}(l:q=1\/q=2)(f:Model u₀ u₁ q)(b:ResidualWindow f)(c: ∀ i,f.k i<=3)(j:f.WF<=5671510)(n3:(three f).card<=96471)(d:K[X][X])(h:IsReduced ((f.F.coeff 1).coeff 4) d)(S:Finset K)(P:K->K[X])(Az:K->Finset I)(a: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))(g: ∀ z∈S,G_val f.WF f.k (Az z)<83301)(e:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (0x52619e72dbac8000*q+2097152*(42*q)):=UgZCore.ugZ _cert rfl rfl l f b c j n3 d h S P Az a g e
end ProximityPrize.SubmissionBinaryLower.uAC1
namespace ProximityPrize.SubmissionBinaryLower.uda
open Polynomial ubi ubw ucq
open uck uf8 ucK ucz
open uoH ueF
open udC hiding Aux
open ug8 ukL umH urJ
open ucV uf4 udR ucF uby
open udH (BadRows)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 5500
variable {K:Type} [Field K] [CharP K 2] {I R B:Type*} [Fintype I] [Fintype R] [Fintype B]
lemma uCPL {w W WF s q T H J JB:ℕ}(hw:1< w)(hs:1<= s)(hH:H<= T)(aD:W/(w-1)<= JB\/J+s<= JB)(x:I-> K)(y:I-> K[X])(hy:∀ i,(y i).natDegree<= q)(k f:I->ℕ)(n:R-> I)(m:B-> I)(ac ab:R->ℕ)(aa:B->ℕ)(c:KerDIdx w WF 1-> K[X])(F:ContactPoly (Polynomial K))(an:F=∑ e,cC (c e)*ucS e.1)(height:mixed q F<= H)(am:Irreducible F)(ah:F.natDegree=1)(ap:contactDeriv F=0)(ax:Irreducible (liftCRat F))(d:K[X][X])(dn:d≠0)(dp:(line d d.derivative).IsPrimitive)(cap:(changedOrdinate (shearRatio d) F).natDegree=4)(aB:∀ j,(F.coeff j).natDegree<=5)(aE:∀ i,twOrdGE (localized (x i) (y i) c) (k i))(au:∀ i,∃ a b,a+b=k i/\twCoeff (localized (x i) (y i) c) a b≠0)(a L:B-> Fibre K)(db:B->ℕ)(hd:∀ i,db i<= JB)(aC:∀ i,L i≠0)(ha:∀ i,Bounds (a i) 0 5 0)(hL:∀ i,Bounds (L i) 0 (db i) H)(az:∀j,evalXAt (F.coeff 1) (x (m j))=0)
  {A:Type*} [Fintype A](aj:Global K w W s q T →ₗ[K] (A -> K))(av:(∑ i,Fintype.card (Seeds (f i) s q T))+
    (∑ r,Fintype.card (ubo.TightTests (ab r) s (ac r) J q (T+s*H)))+
    Fintype.card (ud2 B s JB T H aa)+Fintype.card A+
    Fintype.card (GradedSlots w (W-wdeg w F) (s-1) q (T-mixed q F) (J-4) d.natDegree (seedDegree d)) <
   Fintype.card (GradedSlots w W s q T J d.natDegree (seedDegree d))+
    (∑ i,Fintype.card (Seeds (f i-k i) (s-1) q (T-H)))+
    Fintype.card (ud7 B s JB T H aa db)) :
  ∃ (u:Global K w W s q T)(v:Aux K f k s 1 q T H),aj u=0 /\
   resultant F (source q T u) 1 s≠0/\(changedOrdinate (shearRatio d) (source q T u)).natDegree<= J /\
   (∀ i,twOrdGE (localized (x i) (y i) (decode (width q T) u)-
    localized (x i) (y i) c*multiplier (decode (localWidth q (T-H)) (v i))) (f i)) /\
   (∀ r:R,∀ l< ac r,∀ j,2*ab r+3*s<=2*l+j -> j<= J+4*s ->
    ((ubo.phi F (x (n r)) (y (n r)) u).coeff j).coeff (2*l)=0) /\
   (∀ r:B,remainderConditions (localized (x (m r)) (y (m r)) c) (a r) (L r) (aa r)
    (localSource (x (m r)) (y (m r)) u)):=by
 classical
 let U:=GradedSlots w W s q T J d.natDegree (seedDegree d)-> K;let V:=Aux K f k s 1 q T H;let C:=ud7 B s JB T H aa db-> K;let bx:=x ∘ m;let ad:=y ∘ m;let bf (r:B):=localized (bx r) (ad r) c
 let ay : (U×V)→ₗ[K](Global K w W s q T×V) :=
  ((gradedNative d w W s q T J).comp (LinearMap.fst K U V)).prod (LinearMap.snd K U V)
 let ae:=(gradedNative d w W s q T J).comp
  ((LinearMap.fst K U V).comp (LinearMap.fst K (U×V) C))
 let ar:=(primary f k x y c).comp
  (ay.comp (LinearMap.fst K (U×V) C))
 let ak : ((U×V)×C)→ₗ[K]((r:R)-> ubo.TightTests (ab r) s (ac r) J q (T+s*H)-> K) :=
  LinearMap.pi (fun i =>
   (ubo.uACT F (x (n i)) (y (n i)) (ab i) (ac i) J (T+s*H)).comp ae)
 let af (i:B) : C→ₗ[K] ut0 K s JB T H (db i) (aa i) :=
  LinearMap.pi fun j=>LinearMap.pi fun t=>LinearMap.proj ⟨i,j,t⟩
 let al (i:B) : ((U×V)×C)→ₗ[K] Eqs49 K s JB T H (aa i) :=
  (ug8.urh (bf i) (a i) (L i) (localSource (bx i) (ad i))).comp
   (ae.prod ((af i).comp (LinearMap.snd K (U×V) C)))
 let ag : ((U×V)×C)→ₗ[K](ud2 B s JB T H aa-> K) :=
  LinearMap.pi fun r=>(LinearMap.proj r.2.2).comp ((LinearMap.proj r.2.1).comp (al r.1))
 let rows:=(ar.prod (ak.prod ag)).prod (aj.comp ae)
 have bz (uvz:(U×V)×C) (h:ag uvz=0) (i:B):al i uvz=0:=by
  funext j t;exact congrFun h ⟨i,j,t⟩
 let aq:=(LinearMap.fst K U V).comp (LinearMap.fst K (U×V) C);have ai:0< w:=by omega
 have ao:=an ▸ height
 have hf r j:Bounds ((bf r).coeff (j+1)) (2*(j+1)) 5 H :=
  umH.Sharp.uAHz (by omega) _ _ (hy (m r)) c F an height aB ah (az r) j
 have unique:∀ u,rows u=0 -> aq u=0 -> u=0:=by
  rintro ⟨⟨u,v⟩,z⟩ both eu;have eq:=congrArg Prod.fst both
  have p:primary f k x y c (gradedNative d w W s q T J u,v)=0 :=
   congrArg Prod.fst eq
  change u=0 at eu;have uu:gradedNative d w W s q T J u=0:=by rw[eu,map_zero]
  have vz:v=0:=zero_aux f k x y c ai hs hH hy ao aE au
   (gradedNative d w W s q T J u,v) p uu
  have ez:ag ((u,v),z)=0:=congrArg (fun p=>p.2.2) eq
  have zz:z=0:=by
   funext ⟨i,j,t⟩;let g:=localSource (w:=w) (W:=W) (s:=s) (q:=q) (T:=T) (bx i) (ad i);have e:ae ((u,v),z)=0:=uu;have et:=bz ((u,v),z) ez i
   change ug8.urh (bf i) (a i) (L i) g
    (ae ((u,v),z),af i z)=0 at et
   rw[e] at et
   have hG (j:ℕ):Bounds ((g 0).coeff j) (s+2*j) JB T:=by
    simp only[map_zero,coeff_zero];exact (in_box _ _ _ _).mp (Submodule.zero_mem _)
   have h:=ug8.uAP6 (bf i) (a i) (L i) g (0,af i z)
    hH (hd i) (aC i) (hf i) (ha i) (hL i) hG et g.map_zero
   exact congrFun (congrFun h j) t
  simp[eu,vz,zz]
 have sz :
   Module.finrank K ((Rows K f s q T ×
    (((r:R)-> ubo.TightTests (ab r) s (ac r) J q (T+s*H)-> K)×(ud2 B s JB T H aa-> K))) × (A -> K))+
    Module.finrank K (GradedSlots w (W-wdeg w F) (s-1) q (T-mixed q F)
     (J-4) d.natDegree (seedDegree d)-> K)<Module.finrank K ((U×V)×C):=by
  simp only[Rows,U,V,C,Aux,Module.finrank_prod,Module.finrank_pi,Module.finrank_pi_fintype,
   Finset.card_univ,nsmul_eq_mul]
  simpa only[Nat.add_assoc,Nat.cast_id] using av
 obtain ⟨co,inj⟩:=uAFj dn dp w W s q T J hw F am.ne_zero ah ap cap;obtain ⟨⟨⟨u,v⟩,z⟩,both,notBad⟩:=uAEv rows aq _ co inj unique sz;let o:=gradedNative d w W s q T J u;have zero:=congrArg Prod.fst both;have hp:primary f k x y c (o,v)=0:=congrArg Prod.fst zero;have aw:=uAFk dn dp w W s q T J hw F am ax ah ap u notBad;have aA:=(u4c dn dp w W s q T J hw u).2.2.2.2;have r:=u8S dn dp w W s q T J hw u;refine ⟨o,v,congrArg Prod.snd both,r.symm ▸ aw,r.symm ▸ aA,?_,?_,?_⟩
 .exact uyy f k x y c ai hs hH hy ao (o,v) hp
 .have er:ak ((u,v),z)=0:=congrArg (fun p=>p.2.1) zero
  intro i l hl j lo hi
  have eo:ubo.uACT F (x (n i)) (y (n i)) (ab i) (ac i) J (T+s*H) o=0 :=
   congrFun er i
  exact ubo.uAms F (x (n i)) (y (n i)) (ab i) (ac i) J H ai
   (hy (n i)) height o eo l j hl lo hi
 .have eb:ag ((u,v),z)=0:=congrArg (fun p=>p.2.2) zero
  intro i;have e:=bz ((u,v),z) eb i;let g:=localSource (w:=w) (W:=W) (s:=s) (q:=q) (T:=T) (bx i) (ad i);change ug8.urh (bf i) (a i) (L i) g (o,af i z)=0 at e
  have gr j:Bounds ((g o).coeff j) (s+2*j) JB T:=by
   rcases aD with h | h
   .exact (uAW9 hw (bx i) (ad i) (hy (m i)) o j).mono le_rfl h le_rfl
   .exact (uAlw dn dp hw (bx i) (ad i) (hy (m i)) u j).mono le_rfl h le_rfl
  exact ug8.uAS7 (bf i) (a i) (L i) g (o,af i z)
   hH (hd i) (hf i) (ha i) (hL i) gr e
