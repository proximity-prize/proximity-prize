import ProximityPrize.SubmissionBinaryLower.BlockInfClear51
import ProximityPrize.SubmissionBinaryLower.FourthRoofLift49
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower.ub7
open ulB
open Polynomial ubi ubw ucq
open ucK uck ucz ubo
open ufW ucV
open scoped BigOperators Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 5200
local notation (priority := high) "X" => Polynomial.X
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open uda udC udH ucT.Weighted
theorem Rkv
  {K':Type} [Field K'] [CharP K' 2] [Fintype K']
  {I' R':Type} [Fintype I'] [DecidableEq I'] [Fintype R']
  {w W WF s q T H J d d1 h e β:ℕ} {AB3:K'->ℕ} (hw:1<w) (hs:1<=s) (hH:H<=T)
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
  (U:Finset I') (S:Finset K') (lN:K'->K'[X]) (t:K'[X])
  (p:Bcg F x y k U S lN t H)
  (vK:T+s*H+H<Fintype.card K') (tr:t.natDegree<Fintype.card K')
  (size:T+s*H+(J+4*s)*H<S.card) (qh:q<=H) (sj:s<=J) (even:s%2=0)
  {A:Type} [Fintype A] (R:Finset I') (high:∀i∈R,h<=ALw (m i) (k i) s)
  (YU:Brk A F x y R S lN t s (J+4*s) w (W+s*(WF-(w-1))) (T+s*H) h AB3)
  (ww:w=1048575) (ss:s=2200) (jj:J=13537)
  (lo:w*(J+4*s)<=W+s*(WF-(w-1))) (r:A8R F S (WF-(w-1)) e β)
  (AN3:(∑ i,Fintype.card (sS (m i) s q T))+
    (∑ r,Fintype.card (ubo.ATL (m (reg r)) s (br r) J (T+s*H)))+
    Fintype.card (Rows e (β*2200) (T+s*H)⊕A⊕p.Charge s J (T+s*H) d d1)+
    Fintype.card (AMF w (W+11000*e-AAE w F) (s-1) q (T-UT q F) (J-5))<
   Fintype.card (AMF w (W+11000*e) s q T J)+
    (∑ i,Fintype.card (sS (m i-k i) (s-1) q (T-H)))):
  ∃ (Q:Nd (Polynomial K')) (E:Finset K'),Q≠0/\Q.natDegree<=J+4*s/\
   E.card<=Fintype.card R'*H/\(∀ j a,((Q.coeff j).coeff a).natDegree<=T+s*H)/\
   Vi Q w+2*extra*AIv.card<=W+s*(WF-(w-1))/\
   (∀ i,(k i=0->uht.AQS F (x i) (y i) 1≠0)->AAO (k i) (m i) s d d1 (i∈U)<=YJ Q (x i) (y i)+(if i∈AIv then 2*extra else 0))/\
   ∀ z ∉ E,z∈S ->∀ (Az:Finset I'),(lN z).natDegree<=w->ABm (ZG F z) (lN z)=0 ->
    (∀ i,i∈Az↔(lN z).eval (x i)=(y i).eval z) ->
    (∀i,k i=0→i∈Az->(uht.AQS F (x i) (y i) 1).eval z≠0) ->
    W<(∑ i,if i∈Az then 2*A6W (k i) (m i) d d1 (i∈U) else 2*b i)+4*s*t.natDegree+AB3 z ->
    BCHKSSubstitutionVanish.triEval Q z (lN z)=0:=by
 let JB:=(W+11000*e)/(w-1)
 have BmV:Fintype.card (Aua Empty s JB T H Empty.elim)=0:=by
  simp only[Aua,Fintype.card_sigma,Fintype.sum_empty]
 have BmU:Fintype.card (AyE Empty s JB T H Empty.elim Empty.elim)=0:=by
  simp only[AyE,Fintype.card_sigma,Fintype.sum_empty]
 have hae:
   (∑ i,Fintype.card (sS (m i) s q T))+
    (∑ r,Fintype.card (ubo.ATL (m (reg r)) s (br r) J (T+s*H)))+
    Fintype.card (Aua Empty s JB T H Empty.elim)+
    Fintype.card (Rows e (β*2200) (T+s*H)⊕A⊕p.Charge s J (T+s*H) d d1)+
    Fintype.card (AMF w (W+11000*e-AAE w F) (s-1) q (T-UT q F) (J-5))<
   Fintype.card (AMF w (W+11000*e) s q T J)+
    (∑ i,Fintype.card (sS (m i-k i) (s-1) q (T-H)))+
    Fintype.card (AyE Empty s JB T H Empty.elim Empty.elim):=by
  rw[BmV,BmU,add_zero,add_zero]
  exact AN3
 obtain ⟨e,ZI⟩:=p.M59 w W WF s q T J d d1 e β AB3 h R YU hw slope.le inv A5d hwf hy height
  vK tr size qh sj even ww ss jj lo r
 obtain ⟨u,v,n,td,pr,re,_,ez⟩:=udj.MpO hw hs hH (le_refl JB) x y hy k m reg
  (Empty.elim:Empty->I') br Empty.elim fc F heq height ADE slope inv Ai0 total AY6 ord ATb
  Empty.elim Empty.elim Empty.elim (fun x=>x.elim) (fun x=>x.elim)
  (fun x=>x.elim) (fun x=>x.elim) e hae
 have deg:=udj.uq4 F (source q T u) s J (AY6 0) Uu.le td
 refine Mvq (W:=W) hw hs x y reg AIv extra k m b br cover marks
  fc F heq height ADE slope inv A5d hwf Uu ord AsU AsA
  u v n deg pr re U S lN t p ww ss r ?_
 intro ord
 exact ZI u td n deg (fun i hi a b hh=>ord i a b (hh.trans_le (high i hi))) ez
end
end ProximityPrize.SubmissionBinaryLower.ub7
namespace ProximityPrize.SubmissionBinaryLower.ub7.ulB
open Polynomial ucn ubi ubY ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ucD ucD.N47 ucD.uc3
open ubQ ubQ.ub2 ubQ.ub2.Wz
open ubQ.ub2.Wz.vP.AAA.Reduced.uez
open ucP (ulj)
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority := high) "X" => Polynomial.X
noncomputable section
variable {D:Mt}
section
theorem H9A (D:Mt) (i:Fin 3):D.f0.coeff (2*i.val+1)=(D.gj i).derivative:=by
 rw[D.uqE,ulj]
theorem Gbs (D:Mt) (i:Fin 3):D.f0.coeff (2*i.val)=Mi D i:=D.uvp i
theorem odd_one (D:Mt):D.f0.coeff 1=(D.f1.coeff 0).derivative:=by
 rw[show D.f1.coeff 0=D.gj 0 from D.ukh 0]
 exact H9A D 0
theorem IeS (P:K[X]) (h:P.derivative≠0):P.derivative.natDegree+1<=P.natDegree:=by
 apply natDegree_derivative_lt
 intro z
 exact h (by rw[eq_C_of_natDegree_eq_zero z,derivative_C])
theorem IiI {e:ℕ} (oI:uj3 D e):
  Cap (1048575+e) (D.Mg-1048574) D.f1:=by
 intro j hj
 have b:=le_natDegree_of_ne_zero hj
 rw[D.uhq] at b
 have nz:j%2≠1:=fun h=>hj (D.F9m j h)
 let i:Fin 3:=⟨j/2,by omega⟩
 have t:=(u07 oI i).1
 have ij:2*i.val=j:=by dsimp only[i];omega
 rw[ij,show wY=1048575 by rfl] at t
 rw[show D.f1.coeff j=D.gj i by rw[<-ij,D.ukh],mul_comm _ j,mul_add]
 omega
theorem LRj {e:ℕ} (oI:uj3 D e) (j:ℕ) (nz:D.f0.coeff j≠0):
  (D.f0.coeff j).natDegree+(1048575+e)*j+1<=(D.Mg-1048574)+(1048575+e):=by
 have b:=(le_natDegree_of_ne_zero nz).trans D.uj0
 let i:Fin 3:=⟨j/2,by omega⟩
 have t:=u07 oI i
 simp only[wY] at t
 by_cases z:2*i.val=j
 .rw[show D.f0.coeff j=Mi D i by rw[<-z,Gbs],mul_comm _ j,mul_add]
  rw[z] at t
  omega
 have ij:2*i.val+1=j:=by dsimp only[i] at z ⊢;omega
 rw[<-ij,H9A] at nz ⊢
 have d:=IeS _ nz
 rw[mul_comm _ (2*i.val+1),add_mul,one_mul,mul_add]
 omega
theorem OeW (D:Mt):(D.f0.coeff 0).natDegree+1<=(D.Mg-1048574)+1048575:=by
 rw[show D.f0.coeff 0=Mi D 0 from Gbs D 0]
 have c:=uvy D 0
 simp only[Fin.val_zero,mul_zero,zero_mul,add_zero] at c
 omega
theorem SLM {e:ℕ} (ep:0<e) (oI:uj3 D e) (ct:AYY D):
  (D.f1.coeff 0).natDegree=D.Mg-1048574/\D.f1.coeff 0≠0:=by
 have low:5242875<=D.Mg+1:=D.ARc
 suffices hi:D.Mg-1048574<=(D.f1.coeff 0).natDegree by
  have n:D.f1.coeff 0≠0:=by
   intro z
   rw[z,natDegree_zero] at hi
   omega
  have c:=IiI oI 0 n
  exact ⟨by omega,n⟩
 by_contra! Cfp
 have Kw:A3O 1048575 (D.Mg-1048575) D.f1:=by
  intro j jn
  by_cases z:j=0
  .subst j;omega
  have c:=IiI oI j jn
  have b:0<e*j:=Nat.mul_pos ep (by omega)
  rw[add_mul] at c
  rw[mul_comm j 1048575]
  clear * - c b low
  omega
 have fsmall (j:ℕ) (jn:D.f0.coeff (j+1)≠0):
   (D.f0.coeff (j+1)).natDegree+j*1048575<=D.Mg-1048576:=by
  by_cases z:j=0
  .subst j
   rw[zero_add,odd_one] at jn ⊢
   have c:=IeS _ jn
   omega
  have c:=LRj oI _ jn
  have b:0<e*j:=Nat.mul_pos ep (by omega)
  rw[mul_add,mul_one,add_mul,mul_comm 1048575 j] at c
  omega
 have tail:A3O 1048575 (D.Mg-1048576) D.f0.divX:=by
  intro j jn
  rw[coeff_divX] at jn ⊢
  exact fsmall j jn
 have h0:=JpH D tail Kw
 rcases ct.inf with t|t
 .obtain ⟨j,jn,eq⟩:=GAQ _ _ ct.fw t
  unfold f at eq jn
  rw[coeff_map,show mapRingHom ι (D.f0.coeff j)=(D.f0.coeff j).map ι from rfl,natDegree_map] at eq
  rw[coeff_map] at jn
  have n:D.f0.coeff j≠0:=by intro z;rw[z,map_zero] at jn;exact jn rfl
  cases j with
  | zero=>omega
  | succ i=>have t:=fsmall i n;rw[Nat.succ_mul] at eq;omega
 .obtain ⟨j,jn,eq⟩:=GAQ _ _ ct.hw t
  unfold h at eq jn
  rw[coeff_map,show mapRingHom ι (D.f1.coeff j)=(D.f1.coeff j).map ι from rfl,natDegree_map] at eq
  rw[coeff_map] at jn
  have n:D.f1.coeff j≠0:=by intro z;rw[z,map_zero] at jn;exact jn rfl
  have t:=Kw j n
  unfold N47.H at eq
  omega
end
section
def GXn (u b:K[X]):K[X][X]:=C u.derivative*X+C b*X^2
def DP6 (D:Mt) (u b:K[X]):=C u*D.f0+GXn u b*D.f1
theorem Msv (u b:K[X]) (β:ℕ) (flat:β=0->b=0):
  (GXn u b).natDegree<=1+β:=by
 apply natDegree_add_le_of_degree_le
 .exact natDegree_mul_le.trans (by rw[natDegree_C,natDegree_X];omega)
 by_cases z:β=0
 .rw[flat z,C_0,zero_mul,natDegree_zero];omega
 exact natDegree_mul_le.trans (by rw[natDegree_C,natDegree_X_pow];omega)
theorem Rh1 (u b:K[X]) (d:ℕ) (ud:0<u.natDegree)
  (bd:b≠0->b.natDegree+d+1<=u.natDegree):
  Cap d (u.natDegree+(d-1)) (GXn u b):=by
 have x:Cap d d (X:K[X][X]):=by
  intro i hi
  by_cases h:i=1
  .simp[h]
  exact (hi (by simp[coeff_X,Ne.symm h])).elim
 apply Cap.add
 .exact ((Cap.const u.derivative (natDegree_derivative_le u)).mul x).mono (by omega)
 by_cases h:b=0
 .rw[h,C_0,zero_mul];exact Cap.zero
 have:=bd h
 exact ((Cap.const b le_rfl).mul (x.pow 2)).mono (by omega)
theorem IfU (D:Mt) (u b:K[X]):
  DP6 D u b=C u*D.f0+(C u.derivative*(X*D.f1)+C b*(X*(X*D.f1))):=by
 rw[DP6,GXn,add_mul,pow_two,mul_assoc,mul_assoc,mul_assoc]
theorem Oou (D:Mt) (u b:K[X]):(DP6 D u b).coeff 0=u*Mi D 0:=by
 rw[IfU,coeff_add,coeff_add,coeff_C_mul,coeff_C_mul,coeff_C_mul,
  show D.f0.coeff 0=Mi D 0 from Gbs D 0]
 simp[mul_coeff_zero]
theorem LSP (D:Mt) (u b:K[X]):(DP6 D u b).coeff 1=(u*D.gj 0).derivative:=by
 rw[IfU,coeff_add,coeff_add,coeff_C_mul,coeff_C_mul,coeff_C_mul,
  show D.f0.coeff 1=(D.gj 0).derivative from H9A D 0,coeff_X_mul,coeff_X_mul,
  show D.f1.coeff 0=D.gj 0 from D.ukh 0,derivative_mul]
 simp[mul_coeff_zero,add_comm]
theorem LKl (D:Mt) (u b:K[X]) (i:ℕ):
  (DP6 D u b).coeff (i+1+1)=u*D.f0.coeff (i+1+1)+
   (u.derivative*D.f1.coeff (i+1)+b*D.f1.coeff i):=by
 rw[IfU,coeff_add,coeff_add,coeff_C_mul,coeff_C_mul,coeff_C_mul,coeff_X_mul,coeff_X_mul,coeff_X_mul]
theorem LSO (D:Mt) (u b:K[X]) (i:Fin 3):
  (DP6 D u b).coeff (2*i.val+1)=(u*D.gj i).derivative:=by
 by_cases z:i=0
 .subst i;exact LSP D u b
 let j:=2*i.val-1
 have e:j+1=2*i.val:=by
  have q:i.val≠0:=by intro he;exact z (Fin.ext he)
  dsimp only[j];omega
 rw[<-e,LKl,e,H9A,D.ukh,D.F9m j (by omega),mul_zero,add_zero,derivative_mul,add_comm]
theorem IfT (D:Mt) (u b:K[X]) (i:Fin 3):
  (DP6 D u b).coeff (2*i.val+1+1)=
   u*D.f0.coeff (2*i.val+1+1)+b*D.gj i:=by
 rw[LKl,D.F9m _ (by omega),mul_zero,zero_add,D.ukh]
theorem OdV (T R V M g:K[X]):
  (T*V*M+(R*T).derivative*g)*V=
   T*(M*V^2+(R*V*g).derivative)+R*(T*V*g).derivative:=by
 simp only[derivative_mul]
 linear_combination -(R*T*(V.derivative*g+V*g.derivative))*CharTwo.two_eq_zero (R:=K[X])
theorem Ibq (T R V M g:K[X]) (W d k:ℕ)
  (tn:T≠0) (vn:V≠0) (vd:V.natDegree=T.natDegree+d) (rd:R.natDegree<=T.natDegree)
  (c:(M*V^2+(R*V*g).derivative).natDegree+k<=2*T.natDegree+W)
  (p:(T*V*g).derivative.natDegree+k<=2*T.natDegree+W)
  (nz:T*V*M+(R*T).derivative*g≠0):
  (T*V*M+(R*T).derivative*g).natDegree+(k+2*d)<=(T*V).natDegree+W:=by
 have a:((T*V*M+(R*T).derivative*g)*V).natDegree+k<=3*T.natDegree+W:=by
  rw[OdV]
  refine (Nat.add_le_add_right (natDegree_add_le _ _) k).trans ?_
  have l:=natDegree_mul_le (p:=T) (q:=M*V^2+(R*V*g).derivative)
  have r:=natDegree_mul_le (p:=R) (q:=(T*V*g).derivative)
  omega
 rw[natDegree_mul nz vn] at a
 rw[natDegree_mul tn vn]
 omega
end
section
structure B41 (D:Mt) (T R V:K[X]) (d:ℕ):Prop where
 tn:T≠0
 vn:V≠0
 vd:V.natDegree=T.natDegree+d
 rd:R.natDegree<=T.natDegree
 p0:(T*V*D.gj 0).derivative.natDegree<=2*T.natDegree+D.Mg
 p1:(T*V*D.gj 1).derivative.natDegree+2*d<=2*T.natDegree+D.Mg
 p2:(T*V*D.gj 2).derivative.natDegree+4*d<=2*T.natDegree+D.Mg
 m1:(Mi D 1*V^2+(R*V*D.gj 0).derivative).natDegree<=2*T.natDegree+D.Mg
 m2:(Mi D 2*V^2+(R*V*D.gj 1).derivative).natDegree+2*d<=2*T.natDegree+D.Mg
 m3:(R*V*D.gj 2).derivative.natDegree+4*d<=2*T.natDegree+D.Mg
variable {T R V:K[X]} {d:ℕ}
theorem B41.residual (a:B41 D T R V d):
  Cap d ((T*V).natDegree+D.Mg) (DP6 D (T*V) (R*T).derivative):=by
 let δ:=DP6 D (T*V) (R*T).derivative
 have b:δ.natDegree<=6:=natDegree_add_le_of_degree_le
  (natDegree_mul_le.trans (by rw[natDegree_C];have h:=D.uj0;omega))
  (natDegree_mul_le.trans (by
   have h:=Msv (T*V) (R*T).derivative 1 (by intro h;contradiction)
   rw[D.uhq]
   omega))
 intro j hj
 have jb:=(le_natDegree_of_ne_zero hj).trans b
 have td:=(natDegree_mul a.tn a.vn).trans (congrArg (T.natDegree+·) a.vd)
 interval_cases j
 .rw[Oou,mul_zero,add_zero]
  have m:=uvy D 0
  simp only[Fin.val_zero,mul_zero,zero_mul,add_zero] at m
  exact natDegree_mul_le.trans (Nat.add_le_add_left m _)
 .rw[LSP,mul_one]
  have h:=a.p0
  omega
 .have eq:(DP6 D (T*V) (R*T).derivative).coeff 2=T*V*Mi D 1+(R*T).derivative*D.gj 0:=by
   have q:=IfT D (T*V) (R*T).derivative 0
   rw[show D.f0.coeff (2*(0:Fin 3).val+1+1)=Mi D 1 from Gbs D 1] at q
   exact q
  rw[eq] at hj ⊢
  simpa only [zero_add,mul_comm d 2] using Ibq T R V (Mi D 1) (D.gj 0) D.Mg d 0
   a.tn a.vn a.vd a.rd (by simpa using a.m1) (by simpa using a.p0) hj
 .rw[show (3:ℕ)=2*(1:Fin 3).val+1 by rfl,LSO]
  have h:=a.p1
  simp only[Fin.val_one]
  omega
 .have eq:(DP6 D (T*V) (R*T).derivative).coeff 4=T*V*Mi D 2+(R*T).derivative*D.gj 1:=by
   rw[show (4:ℕ)=2*(1:Fin 3).val+1+1 by rfl,IfT]
   rw[show 2*(1:Fin 3).val+1+1=2*(2:Fin 3).val by rfl,Gbs]
  rw[eq] at hj ⊢
  have h:=Ibq T R V (Mi D 2) (D.gj 1) D.Mg d (2*d) a.tn a.vn a.vd a.rd a.m2 a.p1 hj
  omega
 .rw[show (5:ℕ)=2*(2:Fin 3).val+1 by rfl,LSO]
  have h:=a.p2
  simp only[Fin.val_two]
  omega
 .have eq:(DP6 D (T*V) (R*T).derivative).coeff 6=T*V*0+(R*T).derivative*D.gj 2:=by
   rw[show (6:ℕ)=2*(2:Fin 3).val+1+1 by rfl,IfT,
    coeff_eq_zero_of_natDegree_lt (D.uj0.trans_lt (by decide))]
  rw[eq] at hj ⊢
  have h:=Ibq T R V 0 (D.gj 2) D.Mg d (4*d) a.tn a.vn a.vd a.rd
   (by simpa using a.m3) a.p2 hj
  omega
theorem B41.correction {e β:ℕ} (a:B41 D T R V (1048575+e))
  (flat:β=0->(R*T).derivative=0):
  Nonempty (Shift D.f0 D.f1 (1048575+e) (D.Mg-1048574) e β):=by
 let u:=T*V
 let b:=(R*T).derivative
 have ad:=Msv u b β flat
 refine ⟨⟨u,GXn u b,DP6 D u b,mul_ne_zero a.tn a.vn,?_,?_,?_,ad,?_⟩⟩
 .rw[DP6,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 .have du:u.natDegree=T.natDegree+T.natDegree+(1048575+e):=by
   unfold u
   rw[natDegree_mul a.tn a.vn,a.vd,add_assoc]
  apply Rh1 _ _ _ (by omega)
  intro bn
  have r:=(IeS _ bn).trans natDegree_mul_le
  have h:=a.rd
  change b.natDegree+1<=R.natDegree+T.natDegree at r
  omega
 .have lo:5242875<=D.Mg+1:=D.ARc
  exact a.residual.mono (by unfold u;omega)
 .apply natDegree_add_le_of_degree_le
  .exact natDegree_mul_le.trans (by rw[natDegree_C];have h:=D.uj0;omega)
  exact natDegree_mul_le.trans (by rw[D.uhq];omega)
theorem SS0 {e β:ℕ} (ep:0<e) (oI:uj3 D e)
  (ct:AYY D) (sl:D.F.natDegree<=1)
  (a:B41 D T R V (1048575+e))
  (flat:β=0->(R*T).derivative=0):
  D4D D.F (D.Mg-1048574) e β:=by
 obtain ⟨hd,hn⟩:=SLM ep oI ct
 have hc:=IiI oI
 have hy:=D.uhq.le
 have fc:=LRj oI
 have fz:=OeW D
 have fo:=odd_one D
 have sh:=a.correction flat
 unfold Mt.f1 at hn hd hc hy fo sh
 unfold Mt.f0 at fc fz fo sh
 exact ⟨sl,hn,hd,hc,hy,fc,fz,fo,sh⟩
end
end
end ProximityPrize.SubmissionBinaryLower.ub7.ulB
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.Mt
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.Ra uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:Mt}
attribute [local irreducible] LY
open ucb ucZ ucK ubw
open ucD
namespace Wz
variable {S:Finset K} {q:ℕ} {Kc Kl:I->K} {g:Model Kc Kl q} {P:K->K[X]} {Az:K->Finset I}
variable {f:Wz S q} {w:f.ARE} {j:f.vP} {p:j.AAA} {v:p.Reduced}
noncomputable section
namespace vP.AAA.Reduced
namespace uez
open ub7.ulB
theorem SP9 (u:v.Equiv w) (pin:Pin f w g P Az) (hq:q=1\/q=2)
  (pa:udK.ueG S 84 f.a)
  {z:K} (hz:z∈S) (h0:z=u.z\/z∈u.V) (h:safe v g z) {e:ℕ} (de:AKg v z=e)
  (ep:0<e):
  B41 (pin.d z hz).D (p.r z*v.t) (p.AIo*v.t) v.V (wY+e):=by
 let D:Mt:=(pin.d z hz).D
 have good:p.AJK z:=h0.elim (fun h=>h.symm ▸ u.hz) (u.good z)
 let T:=p.r z*v.t
 have tn:T≠0:=mul_ne_zero good.rn v.tn
 have vn:v.V≠0:=by
  intro n
  unfold AKg at de
  rw[n,natDegree_zero] at de
  omega
 have vd:v.V.natDegree=T.natDegree+wY+e:=by
  unfold T
  rw[natDegree_mul good.rn v.tn]
  unfold AKg at de
  omega
 obtain ⟨U,sz,rd,sm⟩:=JrW u pin hq pa h0 good
 obtain ⟨p0,p1,p2⟩:=IvX U sz _ _ _ _ _ _ _ _ _ _ sm
 have Yw:4*(wY+e)<=g.WF:=by
  have:=h.1
  have lo:=(pin.d z hz).D.ARc
  rw[(pin.d z hz).weight] at lo
  clear * - lo this de
  simp only[wY] at*
  omega
 obtain ⟨co,bo,ao⟩:=Jqr _ _ _ _ _ _ _ _ _ _ tn rfl rd vn vd Yw p0 p1 p2
 obtain ⟨q0,q1,q2⟩:=LWk U sz _ _ _ _ _ _ _ _ _ _ sm
 have m0:(w.M0 z).natDegree<=g.WF:=by
  rw[pin.m0 z hz,<-(pin.d z hz).weight]
  simpa using uvy D 0
 obtain ⟨c1,b1,a1⟩:=Mq9 _ _ _ _ _ _ _ _ _ _ (wY+e) _ tn rfl rd vn (by simpa only [add_assoc] using vd) Yw m0 q0 q1 q2
 rw[<-(pin.d z hz).weight] at co bo ao c1 b1 a1 Yw
 rw[pin.c z hz] at co c1
 rw[pin.b z hz] at bo b1
 rw[pin.a z hz] at ao a1
 rw[pin.m1 z hz] at c1
 rw[pin.m2 z hz] at b1
 exact ⟨tn,vn,by simpa only [add_assoc] using vd,rd,co,bo,ao,c1,b1,a1⟩
theorem HCy (u:v.Equiv w) (pin:Pin f w g P Az) (hq:q=1\/q=2)
  (pa:udK.ueG S 84 f.a)
  (M:Finset K) (ok:∀z∈M,z∈u.V/\safe v g z)
  (β:ℕ) (flat:β=0->p.AE9.derivative=0/\p.AIo.derivative=0):
  A8R g.F M (g.WF-1048574) (AKg v u.z) β:=by
 intro z hz ep
 obtain ⟨h0,h⟩:=ok z hz
 have he:AKg v z=AKg v u.z:=by unfold AKg;rw[u.oY z h0]
 have zS:=(u.good z h0).mem
 let pick:=pin.d z zS
 have sr:pick.D.F.natDegree<=1:=by
  rw[pick.AV0]
  exact natDegree_map_le.trans g.slope.le
 have b:β=0->(p.AIo*v.t*(p.r z*v.t)).derivative=0:=by
  intro x
  obtain ⟨d0,d1⟩:=flat x
  have rz:(p.r z).derivative=0:=by
   simp only[vP.AAA.r,vP.x,map_add,derivative_mul,derivative_C,d0,d1,
    mul_zero,zero_mul,add_zero]
  rw[show p.AIo*v.t*(p.r z*v.t)=p.AIo*p.r z*v.t^2 by ring,derivative_mul,
   derivative_mul,d1,rz,derivative_pow,CharTwo.natCast_eq_mod]
  simp
 have DSG:=SP9 u pin hq pa zS (.inr h0) h he ep
 have oI:=FpN u pin hq pa zS (.inr h0) h he
 have ans:=SS0 ep oI (pin.AHN z zS) sr DSG b
 rw[(pin.d z zS).AV0,(pin.d z zS).weight] at ans
 exact ans
end uez
end vP.AAA.Reduced
end
end Wz
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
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
namespace udl
open ub7.ulB
section
def uky (q H e β:ℕ):ℤ:=
 (197321300+4840000*(β:ℤ))*e*(470000000*q+2200*H+1)
def ula (q H M dt β:ℕ):ℤ:=
 (1-(β:ℤ))*(1658000*dt+4425000*M)*(470000000*q+2200*H+1)
def uhF (q:ℕ) (W WF:ℤ) (H n₀ LG Lc ABk nX M dt o d e β:ℕ):ℤ:=
 ueB q (W+11000*e) WF H n₀ LG Lc ABk nX M dt o d
    +2*ula q H M dt β-uky q H e β
def ugR (t n₀ LG Lc L M dt B o d e β:ℕ):Prop:=
 31845568202041+120384304*Lc+(if 2<=o then 6226023222+562117906*d else 4872183446*o+555046127*d)<
 100000000*t+138298658*n₀+129266102*LG+511440277*L+218679125*M+148440476*dt+81673*B+
  (if β=0 then 176824320*e+12127759*dt+32367513*M else 159122765*e)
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
  (bl:β<=1) (pass:ugR t n₀ LG Lc L M dt B o d e β):
  0<uhF 1 (9138*A48-1+392*(ABk:ℤ)+6262*L+2200*Lc+10384*M+8800*dt+B)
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
   ul0.1,ul0.2,nr] at pass ⊢<;>split_ifs at pass ⊢<;>omega
theorem u7A
  (t n₀ LG Lc ABk nX L M dt B o d e β:ℕ)
  (part:n₀+LG+Lc+ABk+nX=2097152)
  (bl:β<=1) (pass:ugR t n₀ LG Lc L M dt B o d e β):
  0<uhF 1 (9138*A48-1+392*(ABk:ℤ)+6262*L+2200*Lc+10384*M+8800*dt+B)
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
   ul0.1,ul0.2,nr] at pass ⊢<;>split_ifs at pass ⊢<;>omega
end
section
theorem u7D
  (t n₀ LG Lc ABk nX L M dt B o d e β:ℕ)
  (part:n₀+LG+Lc+ABk+nX=2097152)
  (bl:β<=1) (pass:ugR t n₀ LG Lc L M dt B o d e β):
  0<uhF 2 (9138*A48-1+392*(ABk:ℤ)+6262*L+2200*Lc+10384*M+8800*dt+B)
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
   ul0.1,ul0.2,nr] at pass ⊢<;>split_ifs at pass ⊢<;>omega
theorem u7C
  (t n₀ LG Lc ABk nX L M dt B o d e β:ℕ)
  (part:n₀+LG+Lc+ABk+nX=2097152)
  (bl:β<=1) (pass:ugR t n₀ LG Lc L M dt B o d e β):
  0<uhF 2 (9138*A48-1+392*(ABk:ℤ)+6262*L+2200*Lc+10384*M+8800*dt+B)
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
   ul0.1,ul0.2,nr] at pass ⊢<;>split_ifs at pass ⊢<;>omega
end
section
variable {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q)
def Cwy (U:Finset I) (S:Finset K) (P:K->K[X]) (t:K[X]) (p:Data f U S P t) (β:ℕ):Prop:=
  (Fintype.card (p.Charge 2200 13537 (470000000*q+2200*UT q f.F) 7700 9761):ℤ)
   +ula q (UT q f.F) U.card t.natDegree β<=
   AsB q (UT q f.F) (count f.k 0) U.card t.natDegree
theorem u8B (hq:q=1\/q=2) (ACs:5242874<=f.WF) (U:Finset I) (L dt B o d e β:ℕ) (bl:β<=1)
  (height:UT q f.F<=42*q) (lower:5*q<=UT q f.F)
  (nX:ℕ) (part:count f.k 0+count f.k 1+count f.k 3+(regular f).card+nX=2097152)
  (pass:ugR (f.WF-5242874) (count f.k 0) (count f.k 1) (count f.k 3) L U.card dt B o d e β):
  0<uhF q ((ufJ f U L+8800*dt+B:ℕ):ℤ) f.WF (UT q f.F)
   (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card nX U.card dt o d e β:=by
 have W:((ufJ f U L+8800*dt+B:ℕ):ℤ)=9138*A48-1+392*((regular f).card:ℤ)+6262*L+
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
