import ProximityPrize.SubmissionBinaryLower.BlockInfClear51
import ProximityPrize.SubmissionBinaryLower.FourthRoofLift49
set_option linter.all false

set_option Elab.async false

local notation "oQ" => (by omega)
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower.DC
open ulB
open Polynomial ubi ubw ucq
open ucK uck ucz DG
open ufW Fa
open scoped BigOperators Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 5200
local notation (priority:=high) "X" => Polynomial.X
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open MX LA KW Fe.Gl
lemma lkm
  {o:Type} [Field o] [CharP o 2] [Fintype o]
  {D R':Type} [Fintype D] [DecidableEq D] [Fintype R']
  {w W WF s q T H J d d1 h e β:ℕ}{bonus:o->ℕ}(hw:1<w)(hs:1<=s)(hH:H<=T)
  (x:D ↪ o)(y:D->o[X])(hy: ∀ i,(y i).natDegree<=q)
  (k m b:D->ℕ)(l:R'->D)(br:R'→ℕ)
  (R₀:Finset D)(extra:ℕ)
  (wa: ∀ i∈R₀,∃ r,l r=i/\br r=extra)
  (marks: ∀ i,b i≠0 -> ∃ r,l r=i/\br r=b i)
  (fc:KerDIdx w WF 1->o[X])(F:ContactPoly (Polynomial o))
  (wg:F= ∑ e,cC (fc e)*ucS e.1)(height:mixed q F<=H)
  (V:Irreducible F)(B:F.natDegree=1)(wc:contactDeriv F=0)
  (f:wdeg w F<=WF)(wi:w-1<=WF)
  (wb:Irreducible (adY F))(wd:totalDegree F=5)
  (g:(F.coeff 1).natDegree=4)(P: ∀ j,(F.coeff j).natDegree<=5)
  (O: ∀ i,twOrdGE (localized (x i) (y i) fc) (k i))
  (C: ∀ i,∃ a b,a+b=k i/\acO (localized (x i) (y i) fc) a b≠0)
  (wj: ∀ r,k (l r)=2)(wk: ∀ r,GU (F.coeff 1) (x (l r))≠0)
  (U:Finset D)(S:Finset o)(c:o->o[X])(t:o[X])
  (p:auN F x y k U S c t H)
  (wl:T+s*H+H< Fintype.card o)(tr:t.natDegree< Fintype.card o)
  (wm:T+s*H+(J+4*s)*H< S.card)(qh:q<=H)(sj:s<=J)(wf:s%2=0)
  {A:Type} [Fintype A](R:Finset D)(wh:∀i∈R,h<=UL (m i) (k i) s)
  (wo:azj A F x y R S c t s (J+4*s) w (W+s*(WF-(w-1))) (T+s*H) h bonus)
  (ww:w=1048575)(ss:s=2200)(jj:J=13537)
  (lo:w*(J+4*s)<=W+s*(WF-(w-1)))(r:al8 F S (WF-(w-1)) e β)
  (G:(∑ i,Fintype.card (FC (m i) s q T)) +
    (∑ r,Fintype.card (DG.acV (m (l r)) s (br r) J (T+s*H))) +
    Fintype.card (Rows e (β*2200) (T+s*H)⊕A⊕p.aBU s J (T+s*H) d d1) +
    Fintype.card (Tg w (W+11000*e-wdeg w F) (s-1) q (T-mixed q F) (J-5)) <
   Fintype.card (Tg w (W+11000*e) s q T J) +
    (∑ i,Fintype.card (FC (m i-k i) (s-1) q (T-H)))):
  ∃ (Q:BiPoly (Polynomial o))(E:Finset o),Q≠0/\Q.natDegree<=J+4*s /\
   E.card<=Fintype.card R'*H/\(∀ j a,((Q.coeff j).coeff a).natDegree<=T+s*H) /\
   tG Q w+2*extra*R₀.card<=W+s*(WF-(w-1)) /\
   (∀ i,(k i=0->uht.alk F (x i) (y i) 1≠0)->OZ (k i) (m i) s d d1 (i∈U)<=Da Q (x i) (y i)+(if i∈R₀ then 2*extra else 0)) /\
   ∀ z ∉ E,z∈S -> ∀ (Az:Finset D),(c z).natDegree<=w->evalContact (ubu F z) (c z)=0 ->
    (∀ i,i∈Az↔(c z).eval (x i)=(y i).eval z) ->
    (∀i,k i=0->i∈Az->(uht.alk F (x i) (y i) 1).eval z≠0) ->
    W<(∑ i,if i∈Az then 2*al6 (k i) (m i) d d1 (i∈U) else 2*b i)+4*s*t.natDegree+bonus z ->
    BCHKSSubstitutionVanish.triEval Q z (c z)=0:=by
 let JB:=(W+11000*e)/(w-1)
 have N:Fintype.card (akd Empty s JB T H Empty.elim)=0:=by
  simp only[akd,Fintype.card_sigma,Fintype.sum_empty]
 have M:Fintype.card (alu Empty s JB T H Empty.elim Empty.elim)=0:=by
  simp only[alu,Fintype.card_sigma,Fintype.sum_empty]
 have wn:
   (∑ i,Fintype.card (FC (m i) s q T)) +
    (∑ r,Fintype.card (DG.acV (m (l r)) s (br r) J (T+s*H))) +
    Fintype.card (akd Empty s JB T H Empty.elim) +
    Fintype.card (Rows e (β*2200) (T+s*H)⊕A⊕p.aBU s J (T+s*H) d d1) +
    Fintype.card (Tg w (W+11000*e-wdeg w F) (s-1) q (T-mixed q F) (J-5)) <
   Fintype.card (Tg w (W+11000*e) s q T J) +
    (∑ i,Fintype.card (FC (m i-k i) (s-1) q (T-H))) +
    Fintype.card (alu Empty s JB T H Empty.elim Empty.elim):=by
  rw[N,M,add_zero,add_zero]
  exact G
 obtain⟨e,law⟩:=p.hTs w W WF s q T J d d1 e β bonus h R wo hw B.le wc f wi hy height
  wl tr wm qh sj wf ww ss jj lo r
 obtain⟨u,v,n,td,pr,re,_,ez⟩:=udj.fk7 hw hs hH (le_refl JB) x y hy k m l
  (Empty.elim:Empty->D) br Empty.elim fc F wg height V B wc wb wd P O C
  Empty.elim Empty.elim Empty.elim (fun x=>x.elim) (fun x=>x.elim)
  (fun x=>x.elim) (fun x=>x.elim) e wn
 have we:=udj.uq4 F (source q T u) s J (P 0) g.le td
 refine hHj (W:=W) hw hs x y l R₀ extra k m b br wa marks
  fc F wg height V B wc f wi g O wj wk
  u v n we pr re U S c t p ww ss r ?_
 intro O
 exact law u td n we (fun i hi a b hh=>O i a b (hh.trans_le (wh i hi))) ez
end
end DC
namespace DC.ulB
open Polynomial NQ ubi lY ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open Ew Ew.TK Ew.Ns
open ubQ ubQ.ub2 ubQ.ub2.ubr
open ubQ.ub2.ubr.HE.Iu.NO.uez
open Hv (ulj)
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority:=high) "X" => Polynomial.X
noncomputable section
variable {D:kA}
section
lemma coS(D:kA)(i:Fin 3):D.f0.coeff (2*i.val+1)=(D.gj i).derivative:=by
 rw[D.uqE,ulj]
lemma cYX(D:kA)(i:Fin 3):D.f0.coeff (2*i.val)=Mi D i:=D.uvp i
lemma odd_one(D:kA):D.f0.coeff 1=(D.f1.coeff 0).derivative:=by
 rw[show D.f1.coeff 0=D.gj 0 from D.ukh 0]
 exact coS D 0
lemma er9(P:K[X])(h:P.derivative≠0):P.derivative.natDegree+1<=P.natDegree:=by
 apply natDegree_derivative_lt
 intro z
 exact h (by rw[eq_C_of_natDegree_eq_zero z,derivative_C])
lemma eym{e:ℕ}(a:uj3 D e):
  Cap (1048575+e) (D.W_F-1048574) D.f1:=by
 intro j c
 have b:=le_natDegree_of_ne_zero c
 rw[D.uhq] at b
 have f:j%2≠1:=fun h=>c (D.co6 j h)
 let i:Fin 3:=⟨j/2,by omega⟩
 have t:=(u07 a i).1
 have d:2*i.val=j:=by dsimp only[i];omega
 rw[d,show wY=1048575 by rfl] at t
 rw[show D.f1.coeff j=D.gj i by rw[<-d,D.ukh],mul_comm _ j,mul_add]
 omega
lemma f2b{e:ℕ}(a:uj3 D e)(j:ℕ)(c:D.f0.coeff j≠0):
  (D.f0.coeff j).natDegree+(1048575+e)*j+1<=(D.W_F-1048574)+(1048575+e):=by
 have b:=(le_natDegree_of_ne_zero c).trans D.uj0
 let i:Fin 3:=⟨j/2,by omega⟩
 have t:=u07 a i
 simp only[wY] at t
 by_cases z:2*i.val=j
 ·rw[show D.f0.coeff j=Mi D i by rw[<-z,cYX],mul_comm _ j,mul_add]
  rw[z] at t
  omega
 have f:2*i.val+1=j:=by dsimp only[i] at z ⊢;omega
 rw[<-f,coS] at c ⊢
 have d:=er9 _ c
 rw[mul_comm _ (2*i.val+1),add_mul,one_mul,mul_add]
 omega
lemma izp(D:kA):(D.f0.coeff 0).natDegree+1<=(D.W_F-1048574)+1048575:=by
 rw[show D.f0.coeff 0=Mi D 0 from cYX D 0]
 have c:=uvy D 0
 simp only[Fin.val_zero,mul_zero,zero_mul,add_zero] at c
 omega
lemma lW5{e:ℕ}(p:0< e)(g:uj3 D e)(m:adH D):
  (D.f1.coeff 0).natDegree=D.W_F-1048574/\D.f1.coeff 0≠0:=by
 have o:5242875<=D.W_F+1:=D.hWF_lo
 suffices r:D.W_F-1048574<=(D.f1.coeff 0).natDegree by
  have n:D.f1.coeff 0≠0:=by
   intro z
   rw[z,natDegree_zero] at r
   omega
  have c:=eym g 0 n
  exact⟨by omega,n⟩
 by_contra! q
 have k:amw 1048575 (D.W_F-1048575) D.f1:=by
  intro j a
  by_cases z:j=0
  ·subst j;omega
  have c:=eym g j a
  have b:0< e*j:=Nat.mul_pos p oQ
  rw[add_mul] at c
  rw[mul_comm j 1048575]
  clear*-c b o
  omega
 have d (j:ℕ)(a:D.f0.coeff (j+1)≠0):
   (D.f0.coeff (j+1)).natDegree+j*1048575<=D.W_F-1048576:=by
  by_cases z:j=0
  ·subst j
   rw[zero_add,odd_one] at a ⊢
   have c:=er9 _ a
   omega
  have c:=f2b g _ a
  have b:0< e*j:=Nat.mul_pos p oQ
  rw[mul_add,mul_one,add_mul,mul_comm 1048575 j] at c
  omega
 have l:amw 1048575 (D.W_F-1048576) D.f0.divX:=by
  intro j a
  rw[coeff_divX] at a ⊢
  exact d j a
 have s:=ftJ D l k
 rcases m.inf with t|t
 ·obtain⟨j,a,eq⟩:=cLV _ _ m.fw t
  unfold f at eq a
  rw[coeff_map,show mapRingHom ι (D.f0.coeff j)=(D.f0.coeff j).map ι from rfl,natDegree_map] at eq
  rw[coeff_map] at a
  have n:D.f0.coeff j≠0:=by intro z;rw[z,map_zero] at a;exact a rfl
  cases j with
  | zero=>omega
  | succ i=>have t:=d i n;rw[Nat.succ_mul] at eq;omega
 ·obtain⟨j,a,eq⟩:=cLV _ _ m.hw t
  unfold h at eq a
  rw[coeff_map,show mapRingHom ι (D.f1.coeff j)=(D.f1.coeff j).map ι from rfl,natDegree_map] at eq
  rw[coeff_map] at a
  have n:D.f1.coeff j≠0:=by intro z;rw[z,map_zero] at a;exact a rfl
  have t:=k j n
  unfold TK.H at eq
  omega
end
section
def cU3(u b:K[X]):K[X][X]:=C u.derivative*X+C b*X^2
def biy(D:kA)(u b:K[X]):=C u*D.f0+cU3 u b*D.f1
lemma hDT(u b:K[X])(β:ℕ)(a:β=0->b=0):
  (cU3 u b).natDegree<=1+β:=by
 apply natDegree_add_le_of_degree_le
 ·exact natDegree_mul_le.trans (by rw[natDegree_C,natDegree_X];omega)
 by_cases z:β=0
 ·rw[a z,C_0,zero_mul,natDegree_zero];omega
 exact natDegree_mul_le.trans (by rw[natDegree_C,natDegree_X_pow];omega)
lemma lhc(u b:K[X])(d:ℕ)(c:0< u.natDegree)
  (bd:b≠0->b.natDegree+d+1<=u.natDegree):
  Cap d (u.natDegree+(d-1)) (cU3 u b):=by
 have x:Cap d d (X:K[X][X]):=by
  intro i a
  by_cases h:i=1
  ·simp[h]
  exact(a (by simp[coeff_X,Ne.symm h])).elim
 apply Cap.add
 ·exact((Cap.const u.derivative (natDegree_derivative_le u)).mul x).mono oQ
 by_cases h:b=0
 ·rw[h,C_0,zero_mul];exact Cap.zero
 have:=bd h
 exact((Cap.const b le_rfl).mul (x.pow 2)).mono oQ
lemma esF(D:kA)(u b:K[X]):
  biy D u b=C u*D.f0+(C u.derivative*(X*D.f1)+C b*(X*(X*D.f1))):=by
 rw[biy,cU3,add_mul,pow_two,mul_assoc,mul_assoc,mul_assoc]
lemma iOI(D:kA)(u b:K[X]):(biy D u b).coeff 0=u*Mi D 0:=by
 rw[esF,coeff_add,coeff_add,coeff_C_mul,coeff_C_mul,coeff_C_mul,
  show D.f0.coeff 0=Mi D 0 from cYX D 0]
 simp[mul_coeff_zero]
lemma f3g(D:kA)(u b:K[X]):(biy D u b).coeff 1=(u*D.gj 0).derivative:=by
 rw[esF,coeff_add,coeff_add,coeff_C_mul,coeff_C_mul,coeff_C_mul,
  show D.f0.coeff 1=(D.gj 0).derivative from coS D 0,coeff_X_mul,coeff_X_mul,
  show D.f1.coeff 0=D.gj 0 from D.ukh 0,derivative_mul]
 simp[mul_coeff_zero,add_comm]
lemma fTT(D:kA)(u b:K[X])(i:ℕ):
  (biy D u b).coeff (i+1+1)=u*D.f0.coeff (i+1+1)+
   (u.derivative*D.f1.coeff (i+1)+b*D.f1.coeff i):=by
 rw[esF,coeff_add,coeff_add,coeff_C_mul,coeff_C_mul,coeff_C_mul,coeff_X_mul,coeff_X_mul,coeff_X_mul]
lemma f3f(D:kA)(u b:K[X])(i:Fin 3):
  (biy D u b).coeff (2*i.val+1)=(u*D.gj i).derivative:=by
 by_cases z:i=0
 ·subst i;exact f3g D u b
 let j:=2*i.val-1
 have e:j+1=2*i.val:=by
  have q:i.val≠0:=by intro a;exact z (Fin.ext a)
  dsimp only[j];omega
 rw[<-e,fTT,e,coS,D.ukh,D.co6 j oQ,mul_zero,add_zero,derivative_mul,add_comm]
lemma esE(D:kA)(u b:K[X])(i:Fin 3):
  (biy D u b).coeff (2*i.val+1+1)=
   u*D.f0.coeff (2*i.val+1+1)+b*D.gj i:=by
 rw[fTT,D.co6 _ oQ,mul_zero,zero_add,D.ukh]
lemma iyw(T R V M g:K[X]):
  (T*V*M+(R*T).derivative*g)*V=
   T*(M*V^2+(R*V*g).derivative)+R*(T*V*g).derivative:=by
 simp only[derivative_mul]
 linear_combination -(R*T*(V.derivative*g+V*g.derivative))*CharTwo.two_eq_zero (R:=K[X])
lemma eo3(T R V M g:K[X])(W d k:ℕ)
  (f:T≠0)(b:V≠0)(j:V.natDegree=T.natDegree+d)(h:R.natDegree<=T.natDegree)
  (c:(M*V^2+(R*V*g).derivative).natDegree+k<=2*T.natDegree+W)
  (p:(T*V*g).derivative.natDegree+k<=2*T.natDegree+W)
  (e:T*V*M+(R*T).derivative*g≠0):
  (T*V*M+(R*T).derivative*g).natDegree+(k+2*d)<=(T*V).natDegree+W:=by
 have a:((T*V*M+(R*T).derivative*g)*V).natDegree+k<=3*T.natDegree+W:=by
  rw[iyw]
  refine(Nat.add_le_add_right (natDegree_add_le _ _) k).trans ?_
  have l:=natDegree_mul_le (p:=T) (q:=M*V^2+(R*V*g).derivative)
  have r:=natDegree_mul_le (p:=R) (q:=(T*V*g).derivative)
  omega
 rw[natDegree_mul e b] at a
 rw[natDegree_mul f b]
 omega
end
section
structure aJR (D:kA)(T R V:K[X])(d:ℕ):Prop where
 tn:T≠0
 vn:V≠0
 vd:V.natDegree=T.natDegree+d
 rd:R.natDegree<=T.natDegree
 p0:(T*V*D.gj 0).derivative.natDegree<=2*T.natDegree+D.W_F
 p1:(T*V*D.gj 1).derivative.natDegree+2*d<=2*T.natDegree+D.W_F
 p2:(T*V*D.gj 2).derivative.natDegree+4*d<=2*T.natDegree+D.W_F
 m1:(Mi D 1*V^2+(R*V*D.gj 0).derivative).natDegree<=2*T.natDegree+D.W_F
 m2:(Mi D 2*V^2+(R*V*D.gj 1).derivative).natDegree+2*d<=2*T.natDegree+D.W_F
 m3:(R*V*D.gj 2).derivative.natDegree+4*d<=2*T.natDegree+D.W_F
variable {T R V:K[X]}{d:ℕ}
lemma aJR.residual(a:aJR D T R V d):
  Cap d ((T*V).natDegree+D.W_F) (biy D (T*V) (R*T).derivative):=by
 let δ:=biy D (T*V) (R*T).derivative
 have b:δ.natDegree<=6:=natDegree_add_le_of_degree_le
  (natDegree_mul_le.trans (by rw[natDegree_C];have h:=D.uj0;omega))
  (natDegree_mul_le.trans (by
   have h:=hDT (T*V) (R*T).derivative 1 (by intro h;contradiction)
   rw[D.uhq]
   omega))
 intro j c
 have f:=(le_natDegree_of_ne_zero c).trans b
 have g:=(natDegree_mul a.tn a.vn).trans (congrArg (T.natDegree+·) a.vd)
 interval_cases j
 ·rw[iOI,mul_zero,add_zero]
  have m:=uvy D 0
  simp only[Fin.val_zero,mul_zero,zero_mul,add_zero] at m
  exact natDegree_mul_le.trans (Nat.add_le_add_left m _)
 ·rw[f3g,mul_one]
  have h:=a.p0
  omega
 ·have e:(biy D (T*V) (R*T).derivative).coeff 2=T*V*Mi D 1+(R*T).derivative*D.gj 0:=by
   have q:=esE D (T*V) (R*T).derivative 0
   rw[show D.f0.coeff (2*(0:Fin 3).val+1+1)=Mi D 1 from cYX D 1] at q
   exact q
  rw[e] at c ⊢
  simpa only[zero_add,mul_comm d 2] using eo3 T R V (Mi D 1) (D.gj 0) D.W_F d 0
   a.tn a.vn a.vd a.rd (by simpa using a.m1) (by simpa using a.p0) c
 ·rw[show (3:ℕ)=2*(1:Fin 3).val+1 by rfl,f3f]
  have h:=a.p1
  simp only[Fin.val_one]
  omega
 ·have e:(biy D (T*V) (R*T).derivative).coeff 4=T*V*Mi D 2+(R*T).derivative*D.gj 1:=by
   rw[show (4:ℕ)=2*(1:Fin 3).val+1+1 by rfl,esE]
   rw[show 2*(1:Fin 3).val+1+1=2*(2:Fin 3).val by rfl,cYX]
  rw[e] at c ⊢
  have h:=eo3 T R V (Mi D 2) (D.gj 1) D.W_F d (2*d) a.tn a.vn a.vd a.rd a.m2 a.p1 c
  omega
 ·rw[show (5:ℕ)=2*(2:Fin 3).val+1 by rfl,f3f]
  have h:=a.p2
  simp only[Fin.val_two]
  omega
 ·have e:(biy D (T*V) (R*T).derivative).coeff 6=T*V*0+(R*T).derivative*D.gj 2:=by
   rw[show (6:ℕ)=2*(2:Fin 3).val+1+1 by rfl,esE,
    coeff_eq_zero_of_natDegree_lt (D.uj0.trans_lt (by decide))]
  rw[e] at c ⊢
  have h:=eo3 T R V 0 (D.gj 2) D.W_F d (4*d) a.tn a.vn a.vd a.rd
   (by simpa using a.m3) a.p2 c
  omega
lemma aJR.correction{e β:ℕ}(a:aJR D T R V (1048575+e))
  (c:β=0->(R*T).derivative=0):
  Nonempty (auR D.f0 D.f1 (1048575+e) (D.W_F-1048574) e β):=by
 let u:=T*V
 let b:=(R*T).derivative
 have d:=hDT u b β c
 refine⟨⟨u,cU3 u b,biy D u b,mul_ne_zero a.tn a.vn,?_,?_,?_,d,?_⟩⟩
 ·rw[biy,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 ·have g:u.natDegree=T.natDegree+T.natDegree+(1048575+e):=by
   unfold u
   rw[natDegree_mul a.tn a.vn,a.vd,add_assoc]
  apply lhc _ _ _ oQ
  intro f
  have r:=(er9 _ f).trans natDegree_mul_le
  have h:=a.rd
  change b.natDegree+1<=R.natDegree+T.natDegree at r
  omega
 ·have j:5242875<=D.W_F+1:=D.hWF_lo
  exact a.residual.mono (by unfold u;omega)
 ·apply natDegree_add_le_of_degree_le
  ·exact natDegree_mul_le.trans (by rw[natDegree_C];have h:=D.uj0;omega)
  exact natDegree_mul_le.trans (by rw[D.uhq];omega)
lemma l54{e β:ℕ}(m:0< e)(b:uj3 D e)
  (l:adH D)(n:D.F.natDegree<=1)
  (a:aJR D T R V (1048575+e))
  (c:β=0->(R*T).derivative=0):
  bo3 D.F (D.W_F-1048574) e β:=by
 obtain⟨hd,hn⟩:=lW5 m b l
 have j:=eym b
 have k:=D.uhq.le
 have g:=f2b b
 have h:=izp D
 have d:=odd_one D
 have f:=a.correction c
 unfold kA.f1 at hn hd j k d f
 unfold kA.f0 at g h d f
 exact⟨n,hn,hd,j,k,g,h,d,f⟩
end
end
end DC.ulB
namespace ubQ.ub2
open Polynomial NQ ubl ubi lY lY.kA
open ueP Hv VE uef sY
open BE (ueT)
open lY.pX uee Fl uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" => Polynomial.X
variable {D:kA}
attribute [local irreducible] jF
open ucb ucZ ucK ubw
open Ew
namespace ubr
variable {S:Finset K}{q:ℕ}{u₀ u₁:I->K}{g:Model u₀ u₁ q}{P:K->K[X]}{Az:K->Finset I}
variable {f:ubr S q}{w:f.abH}{j:f.HE}{p:j.Iu}{v:p.NO}
noncomputable section
namespace HE.Iu.NO
namespace uez
open DC.ulB
lemma l2V(u:v.Equiv w)(j:Pin f w g P Az)(x:q=1\/q=2)
  (y:TD.ueG S 84 f.a)
  {z:K}(hz:z∈S)(h0:z=u.z\/z∈u.V)(h:safe v g z){e:ℕ}(l:SK v z=e)
  (A:0< e):
  aJR (j.d z hz).D (p.r z*v.t) (p.r₁*v.t) v.V (wY+e):=by
 let D:kA:=(j.d z hz).D
 have good:p.Tt z:=h0.elim (fun h=>h.symm ▸ u.hz) (u.good z)
 let T:=p.r z*v.t
 have tn:T≠0:=mul_ne_zero good.rn v.tn
 have o:v.V≠0:=by
  intro n
  unfold SK at l
  rw[n,natDegree_zero] at l
  omega
 have m:v.V.natDegree=T.natDegree+wY+e:=by
  unfold T
  rw[natDegree_mul good.rn v.tn]
  unfold SK at l
  omega
 obtain⟨U,sz,rd,sm⟩:=fvy u j x y h0 good
 obtain⟨p0,p1,p2⟩:=eLC U sz _ _ _ _ _ _ _ _ _ _ sm
 have k:4*(wY+e)<=g.WF:=by
  have:=h.1
  have s:=(j.d z hz).D.hWF_lo
  rw[(j.d z hz).weight] at s
  clear*-s this l
  simp only[wY] at *
  omega
 obtain⟨co,bo,ao⟩:=fuT _ _ _ _ _ _ _ _ _ _ tn rfl rd o m k p0 p1 p2
 obtain⟨q0,q1,q2⟩:=f9n U sz _ _ _ _ _ _ _ _ _ _ sm
 have m0:(w.M0 z).natDegree<=g.WF:=by
  rw[j.m0 z hz,<-(j.d z hz).weight]
  simpa using uvy D 0
 obtain⟨c1,b1,a1⟩:=hAN _ _ _ _ _ _ _ _ _ _ (wY+e) _ tn rfl rd o (by simpa only[add_assoc] using m) k m0 q0 q1 q2
 rw[<-(j.d z hz).weight] at co bo ao c1 b1 a1 k
 rw[j.c z hz] at co c1
 rw[j.b z hz] at bo b1
 rw[j.a z hz] at ao a1
 rw[j.m1 z hz] at c1
 rw[j.m2 z hz] at b1
 exact⟨tn,o,by simpa only[add_assoc] using m,rd,co,bo,ao,c1,b1,a1⟩
lemma dr3(u:v.Equiv w)(c:Pin f w g P Az)(y:q=1\/q=2)
  (A:TD.ueG S 84 f.a)
  (M:Finset K)(C:∀z∈M,z∈u.V/\safe v g z)
  (β:ℕ)(m:β=0->p.r₀.derivative=0/\p.r₁.derivative=0):
  al8 g.F M (g.WF-1048574) (SK v u.z) β:=by
 intro z B o
 obtain⟨h0,h⟩:=C z B
 have s:SK v z=SK v u.z:=by unfold SK;rw[u.abl z h0]
 have j:=(u.good z h0).mem
 let e:=c.d z j
 have G:e.D.F.natDegree<=1:=by
  rw[e.aed]
  exact natDegree_map_le.trans g.slope.le
 have b:β=0->(p.r₁*v.t*(p.r z*v.t)).derivative=0:=by
  intro x
  obtain⟨d0,d1⟩:=m x
  have E:(p.r z).derivative=0:=by
   simp only[HE.Iu.r,HE.x,map_add,derivative_mul,derivative_C,d0,d1,
    mul_zero,zero_mul,add_zero]
  rw[show p.r₁*v.t*(p.r z*v.t)=p.r₁*p.r z*v.t^2 by ring,derivative_mul,
   derivative_mul,d1,E,derivative_pow,CharTwo.natCast_eq_mod]
  simp
 have l:=l2V u c y A j (.inr h0) h s o
 have n:=cxN u c y A j (.inr h0) h s
 have k:=l54 o n (c.RG z j) G l b
 rw[(c.d z j).aed,(c.d z j).weight] at k
 exact k
end uez
end HE.Iu.NO
end
end ubr
end ubQ.ub2
namespace ueX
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
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
attribute [local irreducible] rankKerD tH
open uht
namespace UG
open DC.ulB
section
def uky(q H e β:ℕ):ℤ:=
 (197321300+4840000*(β:ℤ))*e*(470000000*q+2200*H+1)
def ula(q H M dt β:ℕ):ℤ:=
 (1-(β:ℤ))*(1658000*dt+4425000*M)*(470000000*q+2200*H+1)
def uhF(q:ℕ)(W WF:ℤ)(H n₀ n₁ n₃ a b M dt o d e β:ℕ):ℤ:=
 RF q (W+11000*e) WF H n₀ n₁ n₃ a b M dt o d
  + 2*ula q H M dt β-uky q H e β
def ugR(t n₀ n₁ n₃ L M dt B o d e β:ℕ):Prop:=
 32023969065349+120384304*n₃+(if 2<=o then 7052307931+566434003*d else 4872183446*o+555046127*d) <
 100000000*t+138298658*n₀+129266102*n₁+511440277*L+218679125*M+148440476*dt+81673*B+
  (if β=0 then 176824320*e+12127759*dt+32367513*M else 159122765*e)
lemma u7U(q:ℕ)(W WF:ℤ)(H n₀ n₁ n₃ b c M dt o d e β:ℕ)
  (n:0<q)(m:5*q<=H)(l:H<=42*q)
  (p0:0 < uhF q W WF (5*q) n₀ n₁ n₃ b c M dt o d e β)
  (p1:0 < uhF q W WF (42*q) n₀ n₁ n₃ b c M dt o d e β):
  0 < uhF q W WF H n₀ n₁ n₃ b c M dt o d e β:=by
 have j:(37*(q:ℤ))*uhF q W WF H n₀ n₁ n₃ b c M dt o d e β=
   ((42*(q:ℤ))-H)*uhF q W WF (5*q) n₀ n₁ n₃ b c M dt o d e β +
   ((H:ℤ)-5*q)*uhF q W WF (42*q) n₀ n₁ n₃ b c M dt o d e β:=by
  unfold uhF RF ula uky uhE Ka agh
  push_cast;ring
 by_contra! f
 have k:37*(q:ℤ)*uhF q W WF H n₀ n₁ n₃ b c M dt o d e β<=0:=
  mul_nonpos_of_nonneg_of_nonpos (by positivity) f
 have g:0<=(H:ℤ)-5*q:=by omega
 have h:0<=42*(q:ℤ)-H:=by omega
 rcases(show 0<(H:ℤ)-5*q\/0<42*(q:ℤ)-H by omega) with a | a
 ·have:=mul_pos a p1;have:=mul_nonneg h p0.le;omega
 ·have:=mul_pos a p0;have:=mul_nonneg g p1.le;omega
end
section
lemma u7B
  (t n₀ n₁ n₃ a b L M dt B o d e β:ℕ)
  (f:n₀+n₁+n₃+a+b=2097152)
  (h:β<=1)(c:ugR t n₀ n₁ n₃ L M dt B o d e β):
  0 < uhF 1 (9138*A48-1+392*(a:ℤ)+6262*L+2200*n₃+10384*M+8800*dt+B)
    ((t:ℤ)+5242874) (5*1) n₀ n₁ n₃ a b M dt o d e β:=by
 have g:(a:ℤ)=2097152-(n₀:ℤ)-n₁-n₃-b:=by omega
 rcases(show β=0\/β=1 by omega) with rfl|rfl<;>
  norm_num[ugR,uhF,ula,uky,RF,uhE,Ka,MY,A48,agh,amx,
   ulu.1,ulu.2,
   ult.1,ult.2,
   ulx.1,ulx.2,
   ulw.1,ulw.2,
   ulv.1,ulv.2,
   ulz.1,ulz.2,
   uly.1,uly.2,
   ul1.1,ul1.2,
   ul0.1,ul0.2,g] at c ⊢<;>split_ifs at c ⊢<;>omega
lemma u7A
  (t n₀ n₁ n₃ a b L M dt B o d e β:ℕ)
  (f:n₀+n₁+n₃+a+b=2097152)
  (h:β<=1)(c:ugR t n₀ n₁ n₃ L M dt B o d e β):
  0 < uhF 1 (9138*A48-1+392*(a:ℤ)+6262*L+2200*n₃+10384*M+8800*dt+B)
    ((t:ℤ)+5242874) (42*1) n₀ n₁ n₃ a b M dt o d e β:=by
 have g:(a:ℤ)=2097152-(n₀:ℤ)-n₁-n₃-b:=by omega
 rcases(show β=0\/β=1 by omega) with rfl|rfl<;>
  norm_num[ugR,uhF,ula,uky,RF,uhE,Ka,MY,A48,agh,amx,
   ulu.1,ulu.2,
   ult.1,ult.2,
   ulx.1,ulx.2,
   ulw.1,ulw.2,
   ulv.1,ulv.2,
   ulz.1,ulz.2,
   uly.1,uly.2,
   ul1.1,ul1.2,
   ul0.1,ul0.2,g] at c ⊢<;>split_ifs at c ⊢<;>omega
end
section
lemma u7D
  (t n₀ n₁ n₃ a b L M dt B o d e β:ℕ)
  (f:n₀+n₁+n₃+a+b=2097152)
  (h:β<=1)(c:ugR t n₀ n₁ n₃ L M dt B o d e β):
  0 < uhF 2 (9138*A48-1+392*(a:ℤ)+6262*L+2200*n₃+10384*M+8800*dt+B)
    ((t:ℤ)+5242874) (5*2) n₀ n₁ n₃ a b M dt o d e β:=by
 have g:(a:ℤ)=2097152-(n₀:ℤ)-n₁-n₃-b:=by omega
 rcases(show β=0\/β=1 by omega) with rfl|rfl<;>
  norm_num[ugR,uhF,ula,uky,RF,uhE,Ka,MY,A48,agh,amx,
   ulu.1,ulu.2,
   ult.1,ult.2,
   ulx.1,ulx.2,
   ulw.1,ulw.2,
   ulv.1,ulv.2,
   ulz.1,ulz.2,
   uly.1,uly.2,
   ul1.1,ul1.2,
   ul0.1,ul0.2,g] at c ⊢<;>split_ifs at c ⊢<;>omega
lemma u7C
  (t n₀ n₁ n₃ a b L M dt B o d e β:ℕ)
  (f:n₀+n₁+n₃+a+b=2097152)
  (h:β<=1)(c:ugR t n₀ n₁ n₃ L M dt B o d e β):
  0 < uhF 2 (9138*A48-1+392*(a:ℤ)+6262*L+2200*n₃+10384*M+8800*dt+B)
    ((t:ℤ)+5242874) (42*2) n₀ n₁ n₃ a b M dt o d e β:=by
 have g:(a:ℤ)=2097152-(n₀:ℤ)-n₁-n₃-b:=by omega
 rcases(show β=0\/β=1 by omega) with rfl|rfl<;>
  norm_num[ugR,uhF,ula,uky,RF,uhE,Ka,MY,A48,agh,amx,
   ulu.1,ulu.2,
   ult.1,ult.2,
   ulx.1,ulx.2,
   ulw.1,ulw.2,
   ulv.1,ulv.2,
   ulz.1,ulz.2,
   uly.1,uly.2,
   ul1.1,ul1.2,
   ul0.1,ul0.2,g] at c ⊢<;>split_ifs at c ⊢<;>omega
end
section
variable {u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)
def aUI(U:Finset I)(S:Finset K)(P:K->K[X])(t:K[X])(p:Data f U S P t)(β:ℕ):Prop:=
 (Fintype.card (p.aBU 2200 13537 (470000000*q+2200*mixed q f.F) 7700 9761):ℤ)
  + ula q (mixed q f.F) U.card t.natDegree β <=
  agh q (mixed q f.F) (count f.k 0) U.card t.natDegree
lemma u8B(j:q=1\/q=2)(l:5242874<=f.WF)(U:Finset I)(L dt B o d e β:ℕ)(h:β<=1)
  (height:mixed q f.F<=42*q)(g:5*q<=mixed q f.F)
  (c:ℕ)(a:count f.k 0+count f.k 1+count f.k 3+(regular f).card+c=2097152)
  (b:ugR (f.WF-5242874) (count f.k 0) (count f.k 1) (count f.k 3) L U.card dt B o d e β):
  0< uhF q ((ufJ f U L+8800*dt+B:ℕ):ℤ) f.WF (mixed q f.F)
   (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card c U.card dt o d e β:=by
 have W:((ufJ f U L+8800*dt+B:ℕ):ℤ)=9138*A48-1+392*((regular f).card:ℤ)+6262*L+
   2200*(count f.k 3:ℤ)+10384*U.card+8800*dt+B:=by
  have m:(three f).card=count f.k 3:=rfl
  unfold ufJ A48
  omega
 rw[W]
 have F:(f.WF:ℤ)=((f.WF-5242874:ℕ):ℤ)+5242874:=by omega
 rw[F]
 apply u7U _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ oQ g height
 ·rcases j with rfl|rfl
  ·exact u7B _ _ _ _ _ _ _ _ _ _ _ _ _ _ a h b
  ·exact u7D _ _ _ _ _ _ _ _ _ _ _ _ _ _ a h b
 ·rcases j with rfl|rfl
  ·exact u7A _ _ _ _ _ _ _ _ _ _ _ _ _ _ a h b
  ·exact u7C _ _ _ _ _ _ _ _ _ _ _ _ _ _ a h b
