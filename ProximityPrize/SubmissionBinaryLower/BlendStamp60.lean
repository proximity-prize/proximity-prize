import ProximityPrize.SubmissionBinaryLower.PlainSharp60
import ProximityPrize.SubmissionBinaryLower.FourthPoleTaper48
set_option Elab.async false
set_option linter.all false
noncomputable section
section
section
namespace ProximityPrize.SubmissionBinaryLower.ub7
open ulB
open Polynomial ubi ubw ucq
open ucK uck ucz ubo
open ufW ucV
open scoped BigOperators Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 5200
local notation (priority:=high) "X" =>Polynomial.X
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open uda udC udH ucT.Weighted
theorem uBXE
  {K':Type} [Field K'] [CharP K' 2] [Fintype K']
  {I' R':Type} [Fintype I'] [DecidableEq I'] [Fintype R']
  {w W WF s q T H J d d1 h e β:ℕ} {bonus:K'->ℕ} (hw:1<w) (hs:1<= s) (hH:H<= T)
  (x:I' ↪ K') (y:I'->K'[X]) (hy: ∀ i,(y i).natDegree<= q)
  (k m b:I'->ℕ) (reg:R'->I') (br:R'->ℕ)
  (R₀:Finset I') (extra:ℕ)
  (cover: ∀ i∈R₀,∃ r,reg r=i/\br r=extra)
  (marks: ∀ i,b i≠0-> ∃ r,reg r=i/\br r=b i)
  (fc:KerDIdx w WF 1->K'[X]) (F:ContactPoly (Polynomial K'))
  (heq:F = ∑ e,cC (fc e)*ucS e.1) (height:mixed q F<= H)
  (hirr:Irreducible F) (slope:F.natDegree=1) (inv:contactDeriv F=0)
  (fweight:wdeg w F<= WF) (hwf:w-1<= WF)
  (hirrK:Irreducible (liftCRat F)) (total:totalDegree F=5)
  (quartic:(F.coeff 1).natDegree=4) (fdeg: ∀ j,(F.coeff j).natDegree<=5)
  (ord: ∀ i,twOrdGE (localized (x i) (y i) fc) (k i))
  (exactOrd: ∀ i,∃ a b,a+b=k i/\twCoeff (localized (x i) (y i) fc) a b≠0)
  (kreg: ∀ r,k (reg r)=2) (regF: ∀ r,evalXAt (F.coeff 1) (x (reg r))≠0)
  (U:Finset I') (S:Finset K') (P₀:K'-> K'[X]) (t:K'[X])
  (p:wfu F x y k U S P₀ t H)
  (room:T+s*H+H< Fintype.card K') (tr:t.natDegree< Fintype.card K')
  (size:T+s*H+(J+4*s)*H< S.card) (qh:q<= H) (sj:s<= J) (even:s%2=0)
  {A:Type} [Fintype A] (R:Finset I') (high:∀i∈R,h<= resultantOrder (m i) (k i) s)
  (mov:Travel A F x y R S P₀ t s (J+4*s) w (W+s*(WF-(w-1))) (T+s*H) h bonus)
  (ww:w=1048575) (ss:s=2200) (jj:J=13537)
  (lo:w*(J+4*s)<= W+s*(WF-(w-1))) (r:Ready F S (WF-(w-1)) e β)
  (surplus:(∑ i,Fintype.card (Seeds (m i) s q T)) +
    (∑ r,Fintype.card (ubo.Tests (m (reg r)) s (br r) J (T+s*H))) +
    Fintype.card (Rows e (β*2200) (T+s*H)⊕A⊕p.Charge s J (T+s*H) d d1) +
    Fintype.card (TotalSlots w (W+11000*e-wdeg w F) (s-1) q (T-mixed q F) (J-5)) <
   Fintype.card (TotalSlots w (W+11000*e) s q T J) +
    (∑ i,Fintype.card (Seeds (m i-k i) (s-1) q (T-H)))):
  ∃ (Q:BiPoly (Polynomial K')) (E:Finset K'),Q≠0/\Q.natDegree<= J+4*s/\
   E.card<= Fintype.card R'*H/\(∀ j a,((Q.coeff j).coeff a).natDegree<= T+s*H)/\
   ubm Q w+2*extra*R₀.card<= W+s*(WF-(w-1))/\
   (∀ i,(k i=0->uht.fibre F (x i) (y i) 1≠0)->bill (k i) (m i) s d d1 (i∈U)<= lineOrd Q (x i) (y i)+(if i∈R₀ then 2*extra else 0))/\
   ∀ z ∉ E,z∈S-> ∀ (Az:Finset I'),(P₀ z).natDegree<= w->evalContact (ubu F z) (P₀ z)=0->
    (∀ i,i∈Az↔(P₀ z).eval (x i)=(y i).eval z)->
    (∀i,k i=0->i∈Az->(uht.fibre F (x i) (y i) 1).eval z≠0)->
    W<(∑ i,if i∈Az then 2*fitted (k i) (m i) d d1 (i∈U) else 2*b i)+4*s*t.natDegree+bonus z->
    BCHKSSubstitutionVanish.triEval Q z (P₀ z)=0:=by
 let JB:=(W+11000*e)/(w-1)
 have exRows:Fintype.card (ExceptionalRows Empty s JB T H Empty.elim)=0:=by
  simp only[ExceptionalRows,Fintype.card_sigma,Fintype.sum_empty]
 have exCols:Fintype.card (ExceptionalColumns Empty s JB T H Empty.elim Empty.elim)=0:=by
  simp only[ExceptionalColumns,Fintype.card_sigma,Fintype.sum_empty]
 have hae:
   (∑ i,Fintype.card (Seeds (m i) s q T)) +
    (∑ r,Fintype.card (ubo.Tests (m (reg r)) s (br r) J (T+s*H))) +
    Fintype.card (ExceptionalRows Empty s JB T H Empty.elim) +
    Fintype.card (Rows e (β*2200) (T+s*H)⊕A⊕p.Charge s J (T+s*H) d d1) +
    Fintype.card (TotalSlots w (W+11000*e-wdeg w F) (s-1) q (T-mixed q F) (J-5)) <
   Fintype.card (TotalSlots w (W+11000*e) s q T J) +
    (∑ i,Fintype.card (Seeds (m i-k i) (s-1) q (T-H))) +
    Fintype.card (ExceptionalColumns Empty s JB T H Empty.elim Empty.elim):=by
  rw[exRows,exCols,add_zero,add_zero]
  exact surplus
 obtain ⟨e,law⟩:=p.uBOt w W WF s q T J d d1 e β bonus h R mov hw slope.le inv fweight hwf hy height
  room tr size qh sj even ww ss jj lo r
 obtain ⟨u,v,n,td,pr,re,_,ez⟩:=udj.uA0C hw hs hH (le_refl JB) x y hy k m reg
  (Empty.elim:Empty->I') br Empty.elim fc F heq height hirr slope inv hirrK total fdeg ord exactOrd
  Empty.elim Empty.elim Empty.elim (fun x=>x.elim) (fun x=>x.elim)
  (fun x=>x.elim) (fun x=>x.elim) e hae
 have deg:=udj.uq4 F (source q T u) s J (fdeg 0) quartic.le td
 refine uAru (W:=W) hw hs x y reg R₀ extra k m b br cover marks
  fc F heq height hirr slope inv fweight hwf quartic ord kreg regF
  u v n deg pr re U S P₀ t p ww ss r ?_
 intro ord
 exact law u td n deg (fun i hi a b hh=>ord i a b (hh.trans_le (high i hi))) ez
end
end ProximityPrize.SubmissionBinaryLower.ub7
namespace ProximityPrize.SubmissionBinaryLower.ub7.ulB
open Polynomial ucn ubi ubY ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ucD ucD.N47 ucD.uc3
open ubQ ubQ.ub2 ubQ.ub2.ubr
open ubQ.ub2.ubr.LinearJet.Pencil.Reduced.uez
open ucP (ulj)
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "L" =>AlgebraicClosure K
local notation (priority:=high) "X" =>Polynomial.X
noncomputable section
variable {D:ubN}
section
theorem VSR (D:ubN) (i:Fin 3):D.f0.coeff (2*i.val+1)=(D.gj i).derivative:=by
 rw[D.uqE,ulj]
theorem xbS (D:ubN) (i:Fin 3):D.f0.coeff (2*i.val)=Mi D i:=D.uvp i
theorem xah (D:ubN):D.f0.coeff 1=(D.f1.coeff 0).derivative:=by
 rw[show D.f1.coeff 0=D.gj 0 from D.ukh 0]
 exact VSR D 0
theorem qdc (P:K[X]) (h:P.derivative≠0):P.derivative.natDegree+1<= P.natDegree:=by
 apply natDegree_derivative_lt
 intro z
 exact h (by rw[eq_C_of_natDegree_eq_zero z,derivative_C])
theorem qra {e:ℕ} (jet:uj3 D e):
  Cap (1048575+e) (D.W_F-1048574) D.f1:=by
 intro j hj
 have b:=le_natDegree_of_ne_zero hj
 rw[D.uhq] at b
 have nz:j%2≠1:=fun h=>hj (D.uAAj j h)
 let i:Fin 3:=⟨j/2,by omega⟩
 have t:=(u07 jet i).1
 have ij:2*i.val=j:=by dsimp only[i];omega
 rw[ij,show wY=1048575 by rfl] at t
 rw[show D.f1.coeff j=D.gj i by rw[<-ij,D.ukh],mul_comm _ j,mul_add]
 omega
theorem xoh {e:ℕ} (jet:uj3 D e) (j:ℕ) (nz:D.f0.coeff j≠0):
  (D.f0.coeff j).natDegree+(1048575+e)*j+1<=(D.W_F-1048574)+(1048575+e):=by
 have b:=(le_natDegree_of_ne_zero nz).trans D.uj0
 let i:Fin 3:=⟨j/2,by omega⟩
 have t:=u07 jet i
 simp only[wY] at t
 by_cases z:2*i.val=j
 ·rw[show D.f0.coeff j=Mi D i by rw[<-z,xbS],mul_comm _ j,mul_add]
  rw[z] at t
  omega
 have ij:2*i.val+1=j:=by dsimp only[i] at z ⊢;omega
 rw[<-ij,VSR] at nz ⊢
 have d:=qdc _ nz
 rw[mul_comm _ (2*i.val+1),add_mul,one_mul,mul_add]
 omega
theorem qRp (D:ubN):(D.f0.coeff 0).natDegree+1<=(D.W_F-1048574)+1048575:=by
 rw[show D.f0.coeff 0=Mi D 0 from xbS D 0]
 have c:=uvy D 0
 simp only[Fin.val_zero,mul_zero,zero_mul,add_zero] at c
 omega
theorem uCNZ {e:ℕ} (ep:0< e) (jet:uj3 D e) (ct:ChartNative47 D):
  (D.f1.coeff 0).natDegree=D.W_F-1048574/\D.f1.coeff 0≠0:=by
 have low:5242875<= D.W_F+1:=D.hWF_lo
 suffices hi:D.W_F-1048574<=(D.f1.coeff 0).natDegree by
  have n:D.f1.coeff 0≠0:=by
   intro z
   rw[z,natDegree_zero] at hi
   omega
  have c:=qra jet 0 n
  exact ⟨by omega,n⟩
 by_contra! less
 have cap:WeightedCap 1048575 (D.W_F-1048575) D.f1:=by
  intro j jn
  by_cases z:j=0
  ·subst j;omega
  have c:=qra jet j jn
  have b:0< e*j:=Nat.mul_pos ep (by omega)
  rw[add_mul] at c
  rw[mul_comm j 1048575]
  clear*-c b low
  omega
 have fsmall (j:ℕ) (jn:D.f0.coeff (j+1)≠0):
   (D.f0.coeff (j+1)).natDegree+j*1048575<= D.W_F-1048576:=by
  by_cases z:j=0
  ·subst j
   rw[zero_add,xah] at jn ⊢
   have c:=qdc _ jn
   omega
  have c:=xoh jet _ jn
  have b:0< e*j:=Nat.mul_pos ep (by omega)
  rw[mul_add,mul_one,add_mul,mul_comm 1048575 j] at c
  omega
 have tail:WeightedCap 1048575 (D.W_F-1048576) D.f0.divX:=by
  intro j jn
  rw[coeff_divX] at jn ⊢
  exact fsmall j jn
 have h0:=uAi0 D tail cap
 rcases ct.inf with t|t
 ·obtain ⟨j,jn,eq⟩:=jU6 _ _ ct.fw t
  unfold f at eq jn
  rw[coeff_map,show mapRingHom ι (D.f0.coeff j)=(D.f0.coeff j).map ι from rfl,natDegree_map] at eq
  rw[coeff_map] at jn
  have n:D.f0.coeff j≠0:=by intro z;rw[z,map_zero] at jn;exact jn rfl
  cases j with
  | zero=>omega
  | succ i=>have t:=fsmall i n;rw[Nat.succ_mul] at eq;omega
 ·obtain ⟨j,jn,eq⟩:=jU6 _ _ ct.hw t
  unfold h at eq jn
  rw[coeff_map,show mapRingHom ι (D.f1.coeff j)=(D.f1.coeff j).map ι from rfl,natDegree_map] at eq
  rw[coeff_map] at jn
  have n:D.f1.coeff j≠0:=by intro z;rw[z,map_zero] at jn;exact jn rfl
  have t:=cap j n
  unfold N47.H at eq
  omega
end
section
def adjust (u b:K[X]):K[X][X]:=C u.derivative*X+C b*X^2
def zes (D:ubN) (u b:K[X]):=C u*D.f0+adjust u b*D.f1
theorem uAo1 (u b:K[X]) (β:ℕ) (flat:β=0-> b=0):
  (adjust u b).natDegree<=1+β:=by
 apply natDegree_add_le_of_degree_le
 ·exact natDegree_mul_le.trans (by rw[natDegree_C,natDegree_X];omega)
 by_cases z:β=0
 ·rw[flat z,C_0,zero_mul,natDegree_zero];omega
 exact natDegree_mul_le.trans (by rw[natDegree_C,natDegree_X_pow];omega)
theorem uBTI (u b:K[X]) (d:ℕ) (ud:0< u.natDegree)
  (bd:b≠0-> b.natDegree+d+1<= u.natDegree):
  Cap d (u.natDegree+(d-1)) (adjust u b):=by
 have x:Cap d d (X:K[X][X]):=by
  intro i hi
  by_cases h:i=1
  ·simp[h]
  exact (hi (by simp[coeff_X,Ne.symm h])).elim
 apply Cap.add
 ·exact ((Cap.const u.derivative (natDegree_derivative_le u)).mul x).mono (by omega)
 by_cases h:b=0
 ·rw[h,C_0,zero_mul];exact Cap.zero
 have:=bd h
 exact ((Cap.const b le_rfl).mul (x.pow 2)).mono (by omega)
theorem zZY (D:ubN) (u b:K[X]):
  zes D u b=C u*D.f0+(C u.derivative*(X*D.f1)+C b*(X*(X*D.f1))):=by
 rw[zes,adjust,add_mul,pow_two,mul_assoc,mul_assoc,mul_assoc]
theorem xGG (D:ubN) (u b:K[X]):(zes D u b).coeff 0=u*Mi D 0:=by
 rw[zZY,coeff_add,coeff_add,coeff_C_mul,coeff_C_mul,coeff_C_mul,
  show D.f0.coeff 0=Mi D 0 from xbS D 0]
 simp[mul_coeff_zero]
theorem xdV (D:ubN) (u b:K[X]):(zes D u b).coeff 1=(u*D.gj 0).derivative:=by
 rw[zZY,coeff_add,coeff_add,coeff_C_mul,coeff_C_mul,coeff_C_mul,
  show D.f0.coeff 1=(D.gj 0).derivative from VSR D 0,coeff_X_mul,coeff_X_mul,
  show D.f1.coeff 0=D.gj 0 from D.ukh 0,derivative_mul]
 simp[mul_coeff_zero,add_comm]
theorem qAc (D:ubN) (u b:K[X]) (i:ℕ):
  (zes D u b).coeff (i+1+1)=u*D.f0.coeff (i+1+1)+
   (u.derivative*D.f1.coeff (i+1)+b*D.f1.coeff i):=by
 rw[zZY,coeff_add,coeff_add,coeff_C_mul,coeff_C_mul,coeff_C_mul,coeff_X_mul,coeff_X_mul,coeff_X_mul]
theorem qWJ (D:ubN) (u b:K[X]) (i:Fin 3):
  (zes D u b).coeff (2*i.val+1)=(u*D.gj i).derivative:=by
 by_cases z:i=0
 ·subst i;exact xdV D u b
 let j:=2*i.val-1
 have e:j+1=2*i.val:=by
  have q:i.val≠0:=by intro he;exact z (Fin.ext he)
  dsimp only[j];omega
 rw[<-e,qAc,e,VSR,D.ukh,D.uAAj j (by omega),mul_zero,add_zero,derivative_mul,add_comm]
theorem qdA (D:ubN) (u b:K[X]) (i:Fin 3):
  (zes D u b).coeff (2*i.val+1+1)=
   u*D.f0.coeff (2*i.val+1+1)+b*D.gj i:=by
 rw[qAc,D.uAAj _ (by omega),mul_zero,zero_add,D.ukh]
theorem qJl (T R V M g:K[X]):
  (T*V*M+(R*T).derivative*g)*V=
   T*(M*V^2+(R*V*g).derivative)+R*(T*V*g).derivative:=by
 simp only[derivative_mul]
 linear_combination -(R*T*(V.derivative*g+V*g.derivative))*CharTwo.two_eq_zero (R:=K[X])
theorem zA5 (T R V M g:K[X]) (W d k:ℕ)
  (tn:T≠0) (vn:V≠0) (vd:V.natDegree=T.natDegree+d) (rd:R.natDegree<= T.natDegree)
  (c:(M*V^2+(R*V*g).derivative).natDegree+k<=2*T.natDegree+W)
  (p:(T*V*g).derivative.natDegree+k<=2*T.natDegree+W)
  (nz:T*V*M+(R*T).derivative*g≠0):
  (T*V*M+(R*T).derivative*g).natDegree+(k+2*d)<=(T*V).natDegree+W:=by
 have a:((T*V*M+(R*T).derivative*g)*V).natDegree+k<=3*T.natDegree+W:=by
  rw[qJl]
  refine (Nat.add_le_add_right (natDegree_add_le _ _) k).trans ?_
  have l:=natDegree_mul_le (p:=T) (q:=M*V^2+(R*V*g).derivative)
  have r:=natDegree_mul_le (p:=R) (q:=(T*V*g).derivative)
  omega
 rw[natDegree_mul nz vn] at a
 rw[natDegree_mul tn vn]
 omega
end
section
structure Columns (D:ubN) (T R V:K[X]) (d:ℕ):Prop where
 tn:T≠0
 vn:V≠0
 vd:V.natDegree=T.natDegree+d
 rd:R.natDegree<= T.natDegree
 p0:(T*V*D.gj 0).derivative.natDegree<=2*T.natDegree+D.W_F
 p1:(T*V*D.gj 1).derivative.natDegree+2*d<=2*T.natDegree+D.W_F
 p2:(T*V*D.gj 2).derivative.natDegree+4*d<=2*T.natDegree+D.W_F
 m1:(Mi D 1*V^2+(R*V*D.gj 0).derivative).natDegree<=2*T.natDegree+D.W_F
 m2:(Mi D 2*V^2+(R*V*D.gj 1).derivative).natDegree+2*d<=2*T.natDegree+D.W_F
 m3:(R*V*D.gj 2).derivative.natDegree+4*d<=2*T.natDegree+D.W_F
variable {T R V:K[X]} {d:ℕ}
theorem Columns.residual (a:Columns D T R V d):
  Cap d ((T*V).natDegree+D.W_F) (zes D (T*V) (R*T).derivative):=by
 let δ:=zes D (T*V) (R*T).derivative
 have b:δ.natDegree<=6:=natDegree_add_le_of_degree_le
  (natDegree_mul_le.trans (by rw[natDegree_C];have h:=D.uj0;omega))
  (natDegree_mul_le.trans (by
   have h:=uAo1 (T*V) (R*T).derivative 1 (by intro h;contradiction)
   rw[D.uhq]
   omega))
 intro j hj
 have jb:=(le_natDegree_of_ne_zero hj).trans b
 have td:=(natDegree_mul a.tn a.vn).trans (congrArg (T.natDegree+·) a.vd)
 interval_cases j
 ·rw[xGG,mul_zero,add_zero]
  have m:=uvy D 0
  simp only[Fin.val_zero,mul_zero,zero_mul,add_zero] at m
  exact natDegree_mul_le.trans (Nat.add_le_add_left m _)
 ·rw[xdV,mul_one]
  have h:=a.p0
  omega
 ·have eq:(zes D (T*V) (R*T).derivative).coeff 2=T*V*Mi D 1+(R*T).derivative*D.gj 0:=by
   have q:=qdA D (T*V) (R*T).derivative 0
   rw[show D.f0.coeff (2*(0:Fin 3).val+1+1)=Mi D 1 from xbS D 1] at q
   exact q
  rw[eq] at hj ⊢
  simpa only [zero_add,mul_comm d 2] using zA5 T R V (Mi D 1) (D.gj 0) D.W_F d 0
   a.tn a.vn a.vd a.rd (by simpa using a.m1) (by simpa using a.p0) hj
 ·rw[show (3:ℕ)=2*(1:Fin 3).val+1 by rfl,qWJ]
  have h:=a.p1
  simp only[Fin.val_one]
  omega
 ·have eq:(zes D (T*V) (R*T).derivative).coeff 4=T*V*Mi D 2+(R*T).derivative*D.gj 1:=by
   rw[show (4:ℕ)=2*(1:Fin 3).val+1+1 by rfl,qdA]
   rw[show 2*(1:Fin 3).val+1+1=2*(2:Fin 3).val by rfl,xbS]
  rw[eq] at hj ⊢
  have h:=zA5 T R V (Mi D 2) (D.gj 1) D.W_F d (2*d) a.tn a.vn a.vd a.rd a.m2 a.p1 hj
  omega
 ·rw[show (5:ℕ)=2*(2:Fin 3).val+1 by rfl,qWJ]
  have h:=a.p2
  simp only[Fin.val_two]
  omega
 ·have eq:(zes D (T*V) (R*T).derivative).coeff 6=T*V*0+(R*T).derivative*D.gj 2:=by
   rw[show (6:ℕ)=2*(2:Fin 3).val+1+1 by rfl,qdA,
    coeff_eq_zero_of_natDegree_lt (D.uj0.trans_lt (by decide))]
  rw[eq] at hj ⊢
  have h:=zA5 T R V 0 (D.gj 2) D.W_F d (4*d) a.tn a.vn a.vd a.rd
   (by simpa using a.m3) a.p2 hj
  omega
theorem Columns.correction {e β:ℕ} (a:Columns D T R V (1048575+e))
  (flat:β=0->(R*T).derivative=0):
  Nonempty (Shift D.f0 D.f1 (1048575+e) (D.W_F-1048574) e β):=by
 let u:=T*V
 let b:=(R*T).derivative
 have ad:=uAo1 u b β flat
 refine ⟨⟨u,adjust u b,zes D u b,mul_ne_zero a.tn a.vn,?_,?_,?_,ad,?_⟩⟩
 ·rw[zes,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 ·have du:u.natDegree=T.natDegree+T.natDegree+(1048575+e):=by
   unfold u
   rw[natDegree_mul a.tn a.vn,a.vd,add_assoc]
  apply uBTI _ _ _ (by omega)
  intro bn
  have r:=(qdc _ bn).trans natDegree_mul_le
  have h:=a.rd
  change b.natDegree+1<= R.natDegree+T.natDegree at r
  omega
 ·have lo:5242875<= D.W_F+1:=D.hWF_lo
  exact a.residual.mono (by unfold u;omega)
 ·apply natDegree_add_le_of_degree_le
  ·exact natDegree_mul_le.trans (by rw[natDegree_C];have h:=D.uj0;omega)
  exact natDegree_mul_le.trans (by rw[D.uhq];omega)
theorem uCac {e β:ℕ} (ep:0< e) (jet:uj3 D e)
  (ct:ChartNative47 D) (sl:D.F.natDegree<=1)
  (a:Columns D T R V (1048575+e))
  (flat:β=0->(R*T).derivative=0):
  Roof D.F (D.W_F-1048574) e β:=by
 obtain ⟨hd,hn⟩:=uCNZ ep jet ct
 have hc:=qra jet
 have hy:=D.uhq.le
 have fc:=xoh jet
 have fz:=qRp D
 have fo:=xah D
 have sh:=a.correction flat
 unfold ubN.f1 at hn hd hc hy fo sh
 unfold ubN.f0 at fc fz fo sh
 exact ⟨sl,hn,hd,hc,hy,fc,fz,fo,sh⟩
end
end
end ProximityPrize.SubmissionBinaryLower.ub7.ulB
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "RatK" =>FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" =>Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
open ucb ucZ ucK ubw
open ucD
namespace ubr
variable {S:Finset K} {q:ℕ} {u₀ u₁:I-> K} {g:Model u₀ u₁ q} {P:K-> K[X]} {Az:K-> Finset I}
variable {f:ubr S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}
noncomputable section
namespace LinearJet.Pencil.Reduced
namespace uez
open ub7.ulB
theorem uCXE (u:v.Equiv w) (pin:Pin f w g P Az) (hq:q=1\/q=2)
  (pa:udK.ueG S 84 f.a)
  {z:K} (hz:z∈S) (h0:z=u.z\/z∈u.V) (h:safe v g z) {e:ℕ} (de:excess v z=e)
  (ep:0< e):
  Columns (pin.d z hz).D (p.r z*v.t) (p.r₁*v.t) v.V (wY+e):=by
 let D:ubN:=(pin.d z hz).D
 have good:p.Good z:=h0.elim (fun h=>h.symm ▸ u.hz) (u.good z)
 let T:=p.r z*v.t
 have tn:T≠0:=mul_ne_zero good.rn v.tn
 have vn:v.V≠0:=by
  intro n
  unfold excess at de
  rw[n,natDegree_zero] at de
  omega
 have vd:v.V.natDegree=T.natDegree+wY+e:=by
  unfold T
  rw[natDegree_mul good.rn v.tn]
  unfold excess at de
  omega
 obtain ⟨U,sz,rd,sm⟩:=uAlV u pin hq pa h0 good
 obtain ⟨p0,p1,p2⟩:=jeD U sz _ _ _ _ _ _ _ _ _ _ sm
 have wide:4*(wY+e)<= g.WF:=by
  have:=h.1
  have lo:=(pin.d z hz).D.hWF_lo
  rw[(pin.d z hz).weight] at lo
  clear*-lo this de
  simp only[wY] at *
  omega
 obtain ⟨co,bo,ao⟩:=uAkX _ _ _ _ _ _ _ _ _ _ tn rfl rd vn vd wide p0 p1 p2
 obtain ⟨q0,q1,q2⟩:=xOX U sz _ _ _ _ _ _ _ _ _ _ sm
 have m0:(w.M0 z).natDegree<= g.WF:=by
  rw[pin.m0 z hz,<-(pin.d z hz).weight]
  simpa using uvy D 0
 obtain ⟨c1,b1,a1⟩:=uA86 _ _ _ _ _ _ _ _ _ _ (wY+e) _ tn rfl rd vn (by simpa only [add_assoc] using vd) wide m0 q0 q1 q2
 rw[<-(pin.d z hz).weight] at co bo ao c1 b1 a1 wide
 rw[pin.c z hz] at co c1
 rw[pin.b z hz] at bo b1
 rw[pin.a z hz] at ao a1
 rw[pin.m1 z hz] at c1
 rw[pin.m2 z hz] at b1
 exact ⟨tn,vn,by simpa only [add_assoc] using vd,rd,co,bo,ao,c1,b1,a1⟩
theorem VW0 (u:v.Equiv w) (pin:Pin f w g P Az) (hq:q=1\/q=2)
  (pa:udK.ueG S 84 f.a)
  (M:Finset K) (ok:∀z∈M,z∈u.V/\safe v g z)
  (β:ℕ) (flat:β=0-> p.r₀.derivative=0/\p.r₁.derivative=0):
  Ready g.F M (g.WF-1048574) (excess v u.z) β:=by
 intro z hz ep
 obtain ⟨h0,h⟩:=ok z hz
 have he:excess v z=excess v u.z:=by unfold excess;rw[u.same z h0]
 have zS:=(u.good z h0).mem
 let pick:=pin.d z zS
 have sr:pick.D.F.natDegree<=1:=by
  rw[pick.contact]
  exact natDegree_map_le.trans g.slope.le
 have b:β=0->(p.r₁*v.t*(p.r z*v.t)).derivative=0:=by
  intro x
  obtain ⟨d0,d1⟩:=flat x
  have rz:(p.r z).derivative=0:=by
   simp only[LinearJet.Pencil.r,LinearJet.x,map_add,derivative_mul,derivative_C,d0,d1,
    mul_zero,zero_mul,add_zero]
  rw[show p.r₁*v.t*(p.r z*v.t)=p.r₁*p.r z*v.t^2 by ring,derivative_mul,
   derivative_mul,d1,rz,derivative_pow,CharTwo.natCast_eq_mod]
  simp
 have cols:=uCXE u pin hq pa zS (.inr h0) h he ep
 have jet:=zSJ u pin hq pa zS (.inr h0) h he
 have ans:=uCac ep jet (pin.chart z zS) sr cols b
 rw[(pin.d z zS).contact,(pin.d z zS).weight] at ans
 exact ans
end uez
end LinearJet.Pencil.Reduced
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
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
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
attribute [local irreducible] rankKerD localMoment
open uht
namespace udl
open ub7.ulB
section
def uky (q H e β:ℕ):ℤ:=
 (197321300+4840000*(β:ℤ))*e*(470000000*q+2200*H+1)
def ula (q H M dt β:ℕ):ℤ:=
 (1-(β:ℤ))*(1658000*dt+4425000*M)*(470000000*q+2200*H+1)
def uhF (q:ℕ) (W WF:ℤ) (H n₀ n₁ n₃ nᵣ nₑ M dt o d e β:ℕ):ℤ:=
 ueB q (W+11000*e) WF H n₀ n₁ n₃ nᵣ nₑ M dt o d
    + 2*ula q H M dt β-uky q H e β
def ugR (t n₀ n₁ n₃ L M dt B o d e β:ℕ):Prop:=
 31726154280121+120384304*n₃+(if 2<=o then 6226023222+562117906*d else 4872183446*o+555046127*d) <
 100000000*t+138298658*n₀+129266102*n₁+511440277*L+218679125*M+148440476*dt+81673*B+
  (if β=0 then 176824320*e+12127759*dt+32367513*M else 159122765*e)
theorem u7U (q:ℕ) (W WF:ℤ) (H n₀ n₁ n₃ nᵣ nₑ M dt o d e β:ℕ)
  (hp:0<q) (hl:5*q<= H) (hi:H<=42*q)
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
 rcases (show 0<(H:ℤ)-5*q\/0<42*(q:ℤ)-H by omega) with a | a
 ·have:=mul_pos a p1;have:=mul_nonneg h2 p0.le;omega
 ·have:=mul_pos a p0;have:=mul_nonneg h1 p1.le;omega
end
section
theorem u7B
  (t n₀ n₁ n₃ nᵣ nₑ L M dt B o d e β:ℕ)
  (part:n₀+n₁+n₃+nᵣ+nₑ=2097152)
  (bl:β<=1) (pass:ugR t n₀ n₁ n₃ L M dt B o d e β):
  0 < uhF 1 (9138*A48-1+392*(nᵣ:ℤ)+6262*L+2200*n₃+10384*M+8800*dt+B)
    ((t:ℤ)+5242874) (5*1) n₀ n₁ n₃ nᵣ nₑ M dt o d e β:=by
 have nr:(nᵣ:ℤ)=2097152-(n₀:ℤ)-n₁-n₃-nₑ:=by omega
 rcases (show β=0\/β=1 by omega) with rfl|rfl <;>
  norm_num[ugR,uhF,ula,uky,ueB,uhE,uc6,feeRows,A48,slot,wee,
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
  (t n₀ n₁ n₃ nᵣ nₑ L M dt B o d e β:ℕ)
  (part:n₀+n₁+n₃+nᵣ+nₑ=2097152)
  (bl:β<=1) (pass:ugR t n₀ n₁ n₃ L M dt B o d e β):
  0 < uhF 1 (9138*A48-1+392*(nᵣ:ℤ)+6262*L+2200*n₃+10384*M+8800*dt+B)
    ((t:ℤ)+5242874) (42*1) n₀ n₁ n₃ nᵣ nₑ M dt o d e β:=by
 have nr:(nᵣ:ℤ)=2097152-(n₀:ℤ)-n₁-n₃-nₑ:=by omega
 rcases (show β=0\/β=1 by omega) with rfl|rfl <;>
  norm_num[ugR,uhF,ula,uky,ueB,uhE,uc6,feeRows,A48,slot,wee,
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
  (t n₀ n₁ n₃ nᵣ nₑ L M dt B o d e β:ℕ)
  (part:n₀+n₁+n₃+nᵣ+nₑ=2097152)
  (bl:β<=1) (pass:ugR t n₀ n₁ n₃ L M dt B o d e β):
  0 < uhF 2 (9138*A48-1+392*(nᵣ:ℤ)+6262*L+2200*n₃+10384*M+8800*dt+B)
    ((t:ℤ)+5242874) (5*2) n₀ n₁ n₃ nᵣ nₑ M dt o d e β:=by
 have nr:(nᵣ:ℤ)=2097152-(n₀:ℤ)-n₁-n₃-nₑ:=by omega
 rcases (show β=0\/β=1 by omega) with rfl|rfl <;>
  norm_num[ugR,uhF,ula,uky,ueB,uhE,uc6,feeRows,A48,slot,wee,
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
  (t n₀ n₁ n₃ nᵣ nₑ L M dt B o d e β:ℕ)
  (part:n₀+n₁+n₃+nᵣ+nₑ=2097152)
  (bl:β<=1) (pass:ugR t n₀ n₁ n₃ L M dt B o d e β):
  0 < uhF 2 (9138*A48-1+392*(nᵣ:ℤ)+6262*L+2200*n₃+10384*M+8800*dt+B)
    ((t:ℤ)+5242874) (42*2) n₀ n₁ n₃ nᵣ nₑ M dt o d e β:=by
 have nr:(nᵣ:ℤ)=2097152-(n₀:ℤ)-n₁-n₃-nₑ:=by omega
 rcases (show β=0\/β=1 by omega) with rfl|rfl <;>
  norm_num[ugR,uhF,ula,uky,ueB,uhE,uc6,feeRows,A48,slot,wee,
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
variable {u₀ u₁:I-> K} {q:ℕ} (f:Model u₀ u₁ q)
def wiG (U:Finset I) (S:Finset K) (P:K-> K[X]) (t:K[X]) (p:Data f U S P t) (β:ℕ):Prop:=
  (Fintype.card (p.Charge 2200 13537 (470000000*q+2200*mixed q f.F) 7700 9761):ℤ)
   + ula q (mixed q f.F) U.card t.natDegree β <=
   slot q (mixed q f.F) (count f.k 0) U.card t.natDegree
theorem u8B (hq:q=1\/q=2) (wfLo:5242874<= f.WF) (U:Finset I) (L dt B o d e β:ℕ) (bl:β<=1)
  (height:mixed q f.F<=42*q) (lower:5*q<= mixed q f.F)
  (nₑ:ℕ) (part:count f.k 0+count f.k 1+count f.k 3+(regular f).card+nₑ=2097152)
  (pass:ugR (f.WF-5242874) (count f.k 0) (count f.k 1) (count f.k 3) L U.card dt B o d e β):
  0< uhF q ((ufJ f U L+8800*dt+B:ℕ):ℤ) f.WF (mixed q f.F)
   (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card nₑ U.card dt o d e β:=by
 have W:((ufJ f U L+8800*dt+B:ℕ):ℤ)=9138*A48-1+392*((regular f).card:ℤ)+6262*L+
   2200*(count f.k 3:ℤ)+10384*U.card+8800*dt+B:=by
  have hc:(three f).card=count f.k 3:=rfl
  unfold ufJ A48
  omega
 rw[W]
 have F:(f.WF:ℤ)=((f.WF-5242874:ℕ):ℤ)+5242874:=by omega
 rw[F]
 apply u7U _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega) lower height
 ·rcases hq with rfl|rfl
  ·exact u7B _ _ _ _ _ _ _ _ _ _ _ _ _ _ part bl pass
  ·exact u7D _ _ _ _ _ _ _ _ _ _ _ _ _ _ part bl pass
 ·rcases hq with rfl|rfl
  ·exact u7A _ _ _ _ _ _ _ _ _ _ _ _ _ _ part bl pass
  ·exact u7C _ _ _ _ _ _ _ _ _ _ _ _ _ _ part bl pass
end
end udl
end ProximityPrize.SubmissionBinaryLower.ueX
end
end
section
section UnitClearShape68
section
namespace ProximityPrize.SubmissionBinaryLower.ub7.u3Z
open Polynomial ubi ubw ucq
open ucK uck ucz ubo
open ufW ucV
open scoped BigOperators Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
local notation (priority:=high) "X" =>Polynomial.X
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open uda udC udH ucT.Weighted
open ulB hiding height index Rows wwU wt5 zcV wl5 wwx truncate raising wwS check row_zero ztU
section
def height (e extra k:ℕ):ℕ:=
 if k<=10789 then 5500*e else ((97945+extra-5*k)*e+4)/8
def index (E H k j:ℕ):=(E-1048575*k)+1+((E-1048575*k+1+H*k)%2)+2*j
abbrev Rows (e extra top:ℕ):=(Σk:Fin 19590,Fin (height e extra k)) × Fin (top+1)
private def ant (e extra k:ℤ):=(2*(97949+extra)-5*(k-1))*k*e
theorem wwU (e extra:ℕ):
  2*(∑k∈Finset.range 19590,height e extra k)<=(167093300+2200*extra)*e:=by
 have p: ∑k∈Finset.range 10790,height e extra k=10790*(5500*e):=by
  calc
   _ = ∑ _k∈Finset.range 10790,5500*e:=by
     refine Finset.sum_congr rfl fun k hk=>?_
     rw[Finset.mem_range] at hk
     simp[height,show k<=10789 by omega]
   _=_:=by simp
 have t:16*(∑k∈Finset.Ico 10790 19590,(height e extra k:ℤ)) <=
   ant e extra (19590:ℕ)-ant e extra (10790:ℕ):=by
  rw[<-Finset.sum_Ico_sub (fun k:ℕ=>ant e extra k) (show 10790<=19590 by decide),Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk=>?_
  rw[Finset.mem_Ico] at hk
  have d:8*(height e extra k)<=(97945+extra-5*k)*e+4*e:=by
   unfold height
   rw[ite_eq_right (by omega)]
   by_cases ze:e=0
   ·simp[ze]
   omega
  have fit:5*k<=97945+extra:=by omega
  zify [fit] at d
  unfold ant
  push_cast
  linarith only[d]
 rw[<-Finset.sum_range_add_sum_Ico (height e extra) (show 10790<=19590 by decide),p]
 zify
 unfold ant at t
 push_cast at t
 linarith only[t]
theorem wt5 (e extra top:ℕ):
  2*Fintype.card (Rows e extra top)<=((167093300+2200*extra)*e)*(top+1):=by
 rw[Fintype.card_prod,Fintype.card_sigma,Fintype.card_fin,<-mul_assoc]
 simp only[Fintype.card_fin]
 rw[Fin.sum_univ_eq_sum_range (fun k=>height e extra k)]
 exact Nat.mul_le_mul_right _ (wwU e extra)
theorem zcV (e extra E H k a:ℕ)
  (lo:1048575*k<= E)
  (nz:E< a+1048575*k)
  (even:(a+H*k)%2=0)
  (cap:a+1048575*k<= E+11000*e)
  (tilt:10789< k->4*(a+1048575*k)<=4*E+(97945+extra-5*k)*e):
  ∃ j:Fin (height e extra k),index E H k j=a:=by
 refine ⟨⟨(a-(E-1048575*k+1))/2,?_⟩,?_⟩
 ·unfold height
  split
  ·omega
  specialize tilt (by omega)
  omega
 ·unfold index
  simp only
  omega
end
section
omit [CharP K 2]
def wl5 (h Q:K[X][X]) (D E e extra:ℕ):Prop:=
 ∀ L:ℕ,L<2200-> ∃(u:K[X]) (P R:K[X][X]) (B:ℕ),u≠0/\
  C u*Q=h^(2200-L)*P+R/\P.natDegree<=10789+extra+4*L/\
  Cap D B R/\B+(L+1)*e<= u.natDegree+E+21789*e
theorem wwx (h Q:K[X][X]) (w e H E k a extra:ℕ)
  (ep:0< e) (corner:Corner Q w (w+e) k a)
  (hn:h.coeff 0≠0) (hd:(h.coeff 0).natDegree=H) (hc:Cap (w+e) H h)
  (tc:wl5 h Q (w+e) E e extra)
  (kb:k<=19589) (cap:a+(w+e)*k<= E+21789*e):
  4*(a+w*k)<=4*E+(97945+extra-5*k)*e:=by
 let σ:=E+21789*e-(a+(w+e)*k)
 have high:k*e<=19589*e:=Nat.mul_le_mul_right _ kb
 have eq:σ+(a+w*k)+k*e=E+21789*e:=by
  dsimp only[σ]
  rw[add_mul,mul_comm e k] at cap ⊢
  omega
 have sum:k*e<=(10789+extra)*e+4*σ:=by
  by_cases big:2200*e<=σ
  ·rw[add_mul]
   omega
  let L:=σ/e
  have ll:L<2200:=(Nat.div_lt_iff_lt_mul ep).mpr (by omega)
  have em:L*e<=σ:=Nat.div_mul_le_self _ _
  have el:σ<(L+1)*e:=(Nat.div_lt_iff_lt_mul ep).mp (Nat.lt_succ_self _)
  obtain ⟨u,P,R,B,un,ea,pc,rc,rb⟩:=tc L ll
  have pw:(h^(2200-L)).coeff 0=(h.coeff 0)^(2200-L):=map_pow (constantCoeff:K[X][X]→+*K[X]) h _
  have hn':(h^(2200-L)).coeff 0≠0:=by
   rw[pw]
   exact pow_ne_zero _ hn
  have hd':((h^(2200-L)).coeff 0).natDegree=(2200-L)*H:=by
   rw[pw,natDegree_pow,hd]
  have b:B< u.natDegree+a+(w+e)*k:=by
   rw[add_mul,mul_comm e k]
   omega
  have kk:=uAu5 _ _ Q _ u _ _ _ B _ _ corner hn' hd' (hc.pow _) un ea rc b
  have z:=Nat.mul_le_mul_right e (kk.trans pc)
  rw[add_mul,mul_assoc] at z
  omega
 rw[Nat.sub_mul,show 5*k*e=5*(k*e) by ring,add_mul 97945,add_mul 10789] at *
 omega
end
section
private def Part (h:K[X][X]) (D s J B β L:ℕ) (Q:K[X][X]):Prop:=
 ∃P R:K[X][X],Q=h^(s-L)*P+R/\P.natDegree<= J+β*s+4*L/\Cap D B R
section
omit [CharP K 2]
private theorem wq7 {h:K[X][X]} {D s J B β L:ℕ}:Part h D s J B β L 0:=
 ⟨0,0,by simp,by simp,Cap.zero⟩
private theorem znc {h:K[X][X]} {D s J B β L:ℕ}
  {I:Type} {S:Finset I} {f:I-> K[X][X]}
  (p:∀i∈S,Part h D s J B β L (f i)):Part h D s J B β L (∑i∈S,f i):=by
 induction S using Finset.induction_on with
 | empty=>rw[Finset.sum_empty];exact wq7
 | @insert i S hn ih=>
  obtain ⟨P,R,eq,pd,rc⟩:=p i (Finset.mem_insert_self _ _)
  obtain ⟨P',R',eq',pd',rc'⟩:=ih (fun l hl=>p l (Finset.mem_insert_of_mem hl))
  refine ⟨P+P',R+R',?_,natDegree_add_le_of_degree_le pd pd',rc.add rc'⟩
  rw[Finset.sum_insert hn,eq,eq',mul_add,add_add_add_comm]
private theorem castcap (D m:ℕ):Cap D 0 (m:K[X][X]):=by
 rw[<- C_eq_natCast]
 apply Cap.const
 rw[<- C_eq_natCast,natDegree_C]
private theorem castdeg (m:ℕ):(m:K[X][X]).natDegree=0:=by
 rw[<- C_eq_natCast,natDegree_C]
private theorem lowDegree {g δ A h:K[X][X]} {u:K[X]} {s j l L J β n:ℕ}
  (gs:g.natDegree+j<= J) (dd:δ.natDegree<=5+β) (ad:A.natDegree<=1+β)
  (hd:h.natDegree<=4) (js:j<= s) (lj:l<= j) (ll:l<= L):
  (C u^(s-j)*g*δ^l*A^(j-l)*h^(L-l)*n).natDegree<= J+β*s+4*L:=by
 refine natDegree_mul_le.trans ((Nat.add_le_add_right natDegree_mul_le _).trans ?_)
 have c:(C u^(s-j)).natDegree=0:=by rw[natDegree_pow,natDegree_C,mul_zero]
 have b:(C u^(s-j)*g*δ^l*A^(j-l)).natDegree<=
   g.natDegree+l*(5+β)+(j-l)*(1+β):=by
  refine natDegree_mul_le.trans (Nat.add_le_add ?_ (natDegree_pow_le_of_le _ ad))
  refine natDegree_mul_le.trans (Nat.add_le_add ?_ (natDegree_pow_le_of_le _ dd))
  exact natDegree_mul_le.trans (by rw[c,zero_add])
 rw[castdeg,add_zero]
 refine (Nat.add_le_add b (natDegree_pow_le_of_le _ hd)).trans ?_
 have βb:=Nat.mul_le_mul_right β js
 zify [lj,ll] at gs βb ⊢
 linarith only[gs,βb]
private theorem zyF {W D B H U e s j l L:ℕ}
  (de:e<= D-1) (js:j<= s) (lj:l<= j) (ll:L< l) (gb:B+j*(D-1)<= W):
  (s-j)*U+B+(l*(U+H+(D-1-e))+(j-l)*(U+(D-1)+H)+0)+(s-j)*H <=
   W+s*H+s*U-(L+1)*e:=by
 apply Nat.le_sub_of_add_le
 have b:=Nat.mul_le_mul_right e ll
 zify [js,lj,de] at b gb ⊢
 linarith only[b,gb]
private theorem zvA {f h g:K[X][X]} {W D H e s j J β L:ℕ}
  (t:Shift f h D H e β)
  (hc:Cap D H h) (hd:h.natDegree<=4) (de:e<= D-1) (js:j<= s) (ls:L<= s)
  (gs:g.natDegree+j<= J) (gb:∀i,g.coeff i≠0->(g.coeff i).natDegree+D*i+j*(D-1)<= W):
  Part h D s J (W+s*H+s*t.u.natDegree-(L+1)*e) β L (C (t.u^s)*(g*f^j*h^(s-j))):=by
 have form:C (t.u^s)*(g*f^j*h^(s-j))=C t.u^(s-j)*g*(t.δ+t.A*h)^j*h^(s-j):=by
  rw[map_pow,<-t.eq,mul_pow,show C t.u^s=C t.u^(s-j)*C t.u^j by rw[<-pow_add,Nat.sub_add_cancel js]]
  ring
 rw[form,add_pow,Finset.mul_sum,Finset.sum_mul]
 apply znc
 intro l hl
 have lj:l<= j:=Nat.le_of_lt_succ (Finset.mem_range.mp hl)
 by_cases ll:l<= L
 ·refine ⟨C t.u^(s-j)*g*t.δ^l*t.A^(j-l)*h^(L-l)*(j.choose l),0,?_,
    lowDegree gs t.dd t.ad hd js lj ll,Cap.zero⟩
  have cp:h^(j-l)*h^(s-j)=h^(s-L)*h^(L-l):=by rw[<-pow_add,<-pow_add];congr 1;omega
  rw[mul_pow,add_zero]
  calc
   _=C t.u^(s-j)*g*t.δ^l*t.A^(j-l)*(h^(j-l)*h^(s-j))*(j.choose l):=by ring
   _=_:=by rw[cp];ring
 ·by_cases gz:g=0
  ·simp only[gz,mul_zero,zero_mul];exact wq7
  have ww:j*(D-1)<= W:=by
   have c:=gb g.natDegree (by rw[coeff_natDegree];exact leadingCoeff_ne_zero.mpr gz)
   omega
  have gc:Cap D (W-j*(D-1)) g:=fun i hi=>Nat.le_sub_of_add_le (gb i hi)
  refine ⟨0,_,by rw[mul_zero,zero_add],by simp,?_⟩
  have z:=((((Cap.const t.u le_rfl).pow (s-j)).mul gc).mul
   (((t.dc.pow l).mul ((t.ac.mul hc).pow (j-l))).mul (castcap D (j.choose l)))).mul (hc.pow (s-j))
  exact z.mono (zyF de js lj (by omega) (by omega))
end
theorem truncate (F G:K[X][X][X]) (W H e β:ℕ)
  (t:Shift (F.coeff 0) (F.coeff 1) (1048575+e) H e β)
  (hc:Cap (1048575+e) H (F.coeff 1)) (hd:(F.coeff 1).natDegree<=4)
  (gw:wdeg (1048575+e) G<= W+21789*e)
  (gt:totalDegree G<=10789):
  wl5 (F.coeff 1) (F.resultant G 1 2200) (1048575+e) (W+2200*H) e (β*2200):=by
 intro L l
 let B:=W+21789*e+2200*H+2200*t.u.natDegree-(L+1)*e
 have p:Part (F.coeff 1) (1048575+e) 2200 10789 B β L
   (C (t.u^2200)*(F.resultant G 1 2200)):=by
  rw[unr,Finset.mul_sum]
  apply znc
  intro j hj
  by_cases nz:G.coeff j=0
  ·simp only[nz,zero_mul,mul_zero];exact wq7
  refine zvA t hc hd (by omega) (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) l.le
   (u5n (upw.mp gt) j nz) ?_
  intro i hi
  rw[mul_comm (1048575+e) i]
  exact (ug4 _ _ _).mp gw j i _ (by rw[coeff_natDegree];exact leadingCoeff_ne_zero.mpr hi)
 obtain ⟨P,R,eq,pd,rc⟩:=p
 refine ⟨t.u^2200,P,R,B,pow_ne_zero _ t.un,eq,pd,rc,?_⟩
 have b:(L+1)*e<=2200*e:=Nat.mul_le_mul_right _ l
 rw[natDegree_pow]
 unfold B
 omega
end
section
open ul7
section
omit [CharP K 2] in
theorem raising (G:K[X][X][X]) (W e:ℕ)
  (gw:wdeg 1048575 G<= W+11000*e) (gt:totalDegree G<=10789):
  wdeg (1048575+e) G<= W+21789*e:=by
 apply (ug4 _ _ _).mpr
 intro l j a n
 have nz:(G.coeff l).coeff j≠0:=by intro z;simp[z] at n
 have k:G.coeff l≠0:=by intro z;simp[z] at nz
 have d:=(Nat.add_le_add_right (le_natDegree_of_ne_zero nz) _).trans
  (u5n (upw.mp gt) l k)
 have w:=(ug4 _ _ _).mp gw l j a n
 have high:=Nat.mul_le_mul_right e d
 rw[add_mul] at high
 rw[show 1048575+e-1=1048575-1+e by omega,mul_add,mul_add]
 have base:a+j*1048575+l*1048574<= W+11000*e:=w
 clear*-base high
 rw[show (1048575-1:ℕ)=1048574 by decide]
 have h:=Nat.add_le_add base high
 rw[add_assoc W,<-add_mul 11000] at h
 convert h using 1
 ac_rfl
private theorem FuQ (F:K[X][X][X]) (R:K[X][X]) (W H e β:ℕ)
  (lo:1048575*19589<= W+2200*H) (ep:0< e)
  (p:Roof F H e β)
  (old:Cap 1048575 (W+2200*H+11000*e) R)
  (qd:R.natDegree<=19589)
  (flow0:flow (F.coeff 0) (F.coeff 1) R=0)
  (z:∀k:Fin 19590,∀j:Fin (height e (β*2200) k),(R.coeff k).coeff
   (index (W+2200*H) H k j)=0)
  (fresh:Cap (1048575+e) (W+2200*H+21789*e) R)
  (tc:wl5 (F.coeff 1) R (1048575+e) (W+2200*H) e (β*2200)):
  Cap 1048575 (W+2200*H) R:=by
 by_contra bad
 obtain ⟨k,a,c,n,_⟩:=zAQ R _ _ _ ep bad
 have kb:=(le_natDegree_of_ne_zero c.nz).trans qd
 have cap:=old k c.nz
 have alt:=fresh k c.nz
 rw[c.deg] at cap alt
 have even:=parity _ _ R _ _ _ _ _ c p.hn p.hd p.hc p.fc p.f0 p.f1 flow0
 have top:=wwx _ R _ _ _ _ _ _ _ ep c p.hn p.hd p.hc tc kb alt
 obtain ⟨j,eq⟩:=zcV e (β*2200) (W+2200*H) H k a (by omega) n even cap (fun _=>top)
 have zz:(R.coeff k).coeff (index (W+2200*H) H k j)=0:=z ⟨k,by omega⟩ j
 rw[eq,<-c.deg,coeff_natDegree] at zz
 exact leadingCoeff_ne_zero.mpr c.nz zz
theorem wwS (F G:K[X][X][X]) (W H e β:ℕ)
  (lo:1048575*19589<= W+2200*H) (ep:0< e)
  (p:Roof F H e β) (R:K[X][X]) (eq:R=F.resultant G 1 2200)
  (gw:wdeg 1048575 G<= W+11000*e) (gt:totalDegree G<=10789)
  (old:Cap 1048575 (W+2200*H+11000*e) R)
  (qd:R.natDegree<=19589)
  (flow0:flow (F.coeff 0) (F.coeff 1) R=0)
  (z:∀k:Fin 19590,∀j:Fin (height e (β*2200) k),(R.coeff k).coeff
   (index (W+2200*H) H k j)=0):
  Cap 1048575 (W+2200*H) R:=by
 have w:=raising G W e gw gt
 have fresh:Cap (1048575+e) (W+2200*H+21789*e) R:=by
  apply Cap.zwS
  have d:=uu4 F G (1048575+e) _ _ 1 2200 p.fw w (by omega)
  rw[one_mul,one_mul,Nat.add_sub_cancel] at d
  rw[eq]
  omega
 obtain ⟨t⟩:=p.shift
 refine FuQ F R W H e β lo ep p old qd flow0 z fresh ?_
 rw[eq]
 exact truncate F G W H e β t p.hc p.hy w gt
end
section
def check (E H e β top:ℕ):Tri K→ₗ[K] (Rows e (β*2200) top-> K) where
 toFun Q r:=((Q.coeff r.1.1).coeff (index E H r.1.1 r.1.2)).coeff r.2
 map_add' _ _:=by funext r;simp
 map_smul' _ _:=by funext r;simp only[AddMonoidAlgebra.coeff_smul_apply,RingHom.id_apply,Pi.smul_apply]
section
theorem row_zero (Q:Tri K) (E H e β top:ℕ)
  (test:check E H e β top Q=0)
  (zz:∀k i,((Q.coeff k).coeff i).natDegree<= top)
  (z:K) (k:Fin 19590) (j:Fin (height e (β*2200) k)):
  ((specialize Q z).coeff k).coeff (index E H k j)=0:=by
 let i:=index E H k j
 have t:(Q.coeff k).coeff i=0:=by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro l
  rw[coeff_zero]
  by_cases h:l<= top
  ·exact congrFun test (⟨k,j⟩,⟨l,by omega⟩)
  exact coeff_eq_zero_of_natDegree_lt ((zz _ _).trans_lt (by omega))
 rw[wjN,coeff_map,t,map_zero]
end
theorem ztU (F G:ContactPoly (Polynomial K)) (W H e β top:ℕ)
  (lo:1048575*19589<= W+2200*H) (m:many F H e β top)
  (lf:F.natDegree<=1) (df:contactDeriv F=0)
  (gs:G.natDegree<=2200) (dg:contactDeriv G=0)
  (gw:wdeg 1048575 G<= W+11000*e) (gt:totalDegree G<=10789)
  (Q:Tri K) (eq:Q=F.resultant G 1 2200)
  (qd:Q.natDegree<=19589)
  (zz:∀k i,((Q.coeff k).coeff i).natDegree<= top)
  (old:ubm Q 1048575<= W+2200*H+11000*e)
  (test:check (W+2200*H) H e β top Q=0):
  ubm Q 1048575<= W+2200*H:=by
 by_cases zero:e=0
 ·simpa only [zero,mul_zero,add_zero] using old
 obtain ⟨S,sz,g⟩:=m.resolve_left zero
 refine zBz Q S _ _ _ sz zz ?_
 intro z hz
 have t:=row_zero Q _ _ _ _ _ test zz z
 have c:=zw5 Q z _ _ old
 have b:(specialize Q z).natDegree<=19589:=natDegree_map_le.trans qd
 have f:=zn1 F G 2200 lf gs df dg (by decide) z
 rw[<-eq] at f
 exact wwS (ubu F z) (ubu G z) W H e β lo (by omega) (g z hz)
  (specialize Q z) (by rw[eq,wmJ])
  (urK.uzR _ _ _ gw z) (zBC G z _ gt) c b f t
end
end
end
end ProximityPrize.SubmissionBinaryLower.ub7.u3Z
end
section
namespace ProximityPrize.SubmissionBinaryLower.ub7
open u3Z
open ulB (Ready)
open Polynomial ubi ubw ucq
section
open ucK uck ucz ubo
open ufW ucV
open scoped BigOperators Classical
set_option maxHeartbeats 520000
set_option maxRecDepth 5200
local notation (priority:=high) "X" =>Polynomial.X
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open uda udC udH ucT.Weighted
open ul7 umc BCHKSSubstitutionVanish uht
variable {ι:Type} [Fintype ι] [DecidableEq ι]
variable {F:ContactPoly (Polynomial K)} {x:ι↪K} {y:ι-> K[X]} {k:ι->ℕ} {U:Finset ι}
  {S:Finset K} {P:K-> K[X]} {t:K[X]} {H:ℕ}
open uf8
namespace wfu
variable (p:wfu F x y k U S P t H)
set_option maxHeartbeats 2000000 in
theorem uBOu [Fintype K] {E:Type} (w W WF s q T J d b e β:ℕ) (bonus:K->ℕ) (h:ℕ)
  (R:Finset ι) (mov:Travel E F x y R S P t s (J+4*s) w (W+s*(WF-(w-1))) (T+s*H) h bonus)
  (hw:1< w) (lf:F.natDegree<=1) (df:contactDeriv F=0)
  (fweight:wdeg w F<= WF) (hwf:w-1<= WF)
  (hy:∀i,(y i).natDegree<= q) (hf:mixed q F<= H)
  (room:T+s*H+H< Fintype.card K) (tr:t.natDegree< Fintype.card K)
  (size:T+s*H+(J+4*s)*H< S.card) (qh:q<= H) (sj:s<= J) (even:s%2=0)
  (ww:w=1048575) (ss:s=2200) (jj:J=10789)
  (lo:w*(J+4*s)<= W+s*(WF-(w-1))) (r:Ready F S (WF-(w-1)) e β):
  ∃A:Global K w (W+11000*e) s q T→ₗ[K] (Rows e (β*2200) (T+s*H)⊕E⊕p.Charge s J (T+s*H) d b-> K),
   ∀u:Global K w (W+11000*e) s q T,totalDegree (source q T u)<= J->
   F.resultant (source q T u) 1 s≠0->(F.resultant (source q T u) 1 s).natDegree<= J+4*s->
   (∀i∈R,OrdGE (F.resultant (source q T u) 1 s) (x i) (y i) h)->
   A u=0->wpF F (source q T u) x y k U S P t s d b/\Moved x S P t bonus F (source q T u)/\
    ubm (F.resultant (source q T u) 1 s) w<= W+s*(WF-(w-1)):=by
 obtain ⟨av,lv⟩:=mov
 obtain ⟨at₁,lt⟩:=p.gate s J (T+s*H) d b q lf df hy hf room tr size qh sj even
 let c:Tri K→ₗ[K] (Rows e (β*2200) (T+s*H)-> K):=
  check (W+s*(WF-(w-1))) (WF-(w-1)) e β (T+s*H)
 refine ⟨(stack c (stack av at₁)).comp (raw F w (W+11000*e) s q T),?_⟩
 intro u td qn qd ord tests
 let G:=source q T u
 let Q:=F.resultant G 1 s
 obtain ⟨tc,tx⟩:=wrI c (stack av at₁) Q tests
 obtain ⟨tv,tt⟩:=wrI av at₁ Q tx
 obtain ⟨dg,gs,gw,gz⟩:=unI (show 0< w by omega) u
 have wt:=ubo.uv9 F G q H T s hf gz
 have zz (i j:ℕ):((Q.coeff i).coeff j).natDegree<= T+s*H:=by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro l hl
  by_contra hn
  have hh:=wt j i l hn
  simp only[zero_mul,zero_add,one_mul] at hh
  omega
 have h:ubm Q w<= W+s*(WF-(w-1)):=by
  have old:ubm Q w<= W+s*(WF-(w-1))+11000*e:=by
   rw[add_right_comm]
   simpa only [one_mul] using uu4 F G w WF (W+11000*e) 1 s fweight gw (by simpa using hwf)
  have m:=r.many (top:=T+s*H) (by omega)
  subst w s J
  exact ztU F G W (WF-(1048575-1)) e β (T+2200*H) lo m lf df gs dg gw td Q rfl qd zz old tc
 refine ⟨lt G gs dg td Q rfl qn qd zz wt tt,lv G gs dg Q rfl qd zz ?_ ord tv,h⟩
 intro j
 by_cases hj:Q.coeff j=0
 ·simp[hj]
 exact Nat.le_sub_of_add_le ((ukg Q w j hj).trans h)
end wfu
end
end
end ProximityPrize.SubmissionBinaryLower.ub7
end
end UnitClearShape68
section UnitGainShape68
section
namespace ProximityPrize.SubmissionBinaryLower.ub7
open u3Z
open ulB (Ready)
open Polynomial ubi ubw ucq
open ucK uck ucz ubo
open ufW ucV
open scoped BigOperators Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 5200
local notation (priority:=high) "X" =>Polynomial.X
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open uda udC udH ucT.Weighted
theorem uBXG
  {K':Type} [Field K'] [CharP K' 2] [Fintype K']
  {I' R':Type} [Fintype I'] [DecidableEq I'] [Fintype R']
  {w W WF s q T H J d d1 h e β:ℕ} {bonus:K'->ℕ} (hw:1<w) (hs:1<= s) (hH:H<= T)
  (x:I' ↪ K') (y:I'->K'[X]) (hy: ∀ i,(y i).natDegree<= q)
  (k m b:I'->ℕ) (reg:R'->I') (br:R'->ℕ)
  (R₀:Finset I') (extra:ℕ)
  (cover: ∀ i∈R₀,∃ r,reg r=i/\br r=extra)
  (marks: ∀ i,b i≠0-> ∃ r,reg r=i/\br r=b i)
  (fc:KerDIdx w WF 1->K'[X]) (F:ContactPoly (Polynomial K'))
  (heq:F = ∑ e,cC (fc e)*ucS e.1) (height:mixed q F<= H)
  (hirr:Irreducible F) (slope:F.natDegree=1) (inv:contactDeriv F=0)
  (fweight:wdeg w F<= WF) (hwf:w-1<= WF)
  (hirrK:Irreducible (liftCRat F)) (total:totalDegree F=5)
  (quartic:(F.coeff 1).natDegree=4) (fdeg: ∀ j,(F.coeff j).natDegree<=5)
  (ord: ∀ i,twOrdGE (localized (x i) (y i) fc) (k i))
  (exactOrd: ∀ i,∃ a b,a+b=k i/\twCoeff (localized (x i) (y i) fc) a b≠0)
  (kreg: ∀ r,k (reg r)=2) (regF: ∀ r,evalXAt (F.coeff 1) (x (reg r))≠0)
  (U:Finset I') (S:Finset K') (P₀:K'-> K'[X]) (t:K'[X])
  (p:wfu F x y k U S P₀ t H)
  (room:T+s*H+H< Fintype.card K') (tr:t.natDegree< Fintype.card K')
  (size:T+s*H+(J+4*s)*H< S.card) (qh:q<= H) (sj:s<= J) (even:s%2=0)
  {A:Type} [Fintype A] (R:Finset I') (high:∀i∈R,h<= resultantOrder (m i) (k i) s)
  (mov:Travel A F x y R S P₀ t s (J+4*s) w (W+s*(WF-(w-1))) (T+s*H) h bonus)
  (ww:w=1048575) (ss:s=2200) (jj:J=10789)
  (lo:w*(J+4*s)<= W+s*(WF-(w-1))) (r:Ready F S (WF-(w-1)) e β)
  (surplus:(∑ i,Fintype.card (Seeds (m i) s q T)) +
    (∑ r,Fintype.card (ubo.Tests (m (reg r)) s (br r) J (T+s*H))) +
    Fintype.card (Rows e (β*2200) (T+s*H)⊕A⊕p.Charge s J (T+s*H) d d1) +
    Fintype.card (TotalSlots w (W+11000*e-wdeg w F) (s-1) q (T-mixed q F) (J-5)) <
   Fintype.card (TotalSlots w (W+11000*e) s q T J) +
    (∑ i,Fintype.card (Seeds (m i-k i) (s-1) q (T-H)))):
  ∃ (Q:BiPoly (Polynomial K')) (E:Finset K'),Q≠0/\Q.natDegree<= J+4*s/\
   E.card<= Fintype.card R'*H/\(∀ j a,((Q.coeff j).coeff a).natDegree<= T+s*H)/\
   ubm Q w+2*extra*R₀.card<= W+s*(WF-(w-1))/\
   (∀ i,(k i=0->uht.fibre F (x i) (y i) 1≠0)->bill (k i) (m i) s d d1 (i∈U)<= lineOrd Q (x i) (y i)+(if i∈R₀ then 2*extra else 0))/\
   ∀ z ∉ E,z∈S-> ∀ (Az:Finset I'),(P₀ z).natDegree<= w->evalContact (ubu F z) (P₀ z)=0->
    (∀ i,i∈Az↔(P₀ z).eval (x i)=(y i).eval z)->
    (∀i,k i=0->i∈Az->(uht.fibre F (x i) (y i) 1).eval z≠0)->
    W<(∑ i,if i∈Az then 2*fitted (k i) (m i) d d1 (i∈U) else 2*b i)+4*s*t.natDegree+bonus z->
    BCHKSSubstitutionVanish.triEval Q z (P₀ z)=0:=by
 let JB:=(W+11000*e)/(w-1)
 have exRows:Fintype.card (ExceptionalRows Empty s JB T H Empty.elim)=0:=by
  simp only[ExceptionalRows,Fintype.card_sigma,Fintype.sum_empty]
 have exCols:Fintype.card (ExceptionalColumns Empty s JB T H Empty.elim Empty.elim)=0:=by
  simp only[ExceptionalColumns,Fintype.card_sigma,Fintype.sum_empty]
 have hae:
   (∑ i,Fintype.card (Seeds (m i) s q T)) +
    (∑ r,Fintype.card (ubo.Tests (m (reg r)) s (br r) J (T+s*H))) +
    Fintype.card (ExceptionalRows Empty s JB T H Empty.elim) +
    Fintype.card (Rows e (β*2200) (T+s*H)⊕A⊕p.Charge s J (T+s*H) d d1) +
    Fintype.card (TotalSlots w (W+11000*e-wdeg w F) (s-1) q (T-mixed q F) (J-5)) <
   Fintype.card (TotalSlots w (W+11000*e) s q T J) +
    (∑ i,Fintype.card (Seeds (m i-k i) (s-1) q (T-H))) +
    Fintype.card (ExceptionalColumns Empty s JB T H Empty.elim Empty.elim):=by
  rw[exRows,exCols,add_zero,add_zero]
  exact surplus
 obtain ⟨e,law⟩:=p.uBOu w W WF s q T J d d1 e β bonus h R mov hw slope.le inv fweight hwf hy height
  room tr size qh sj even ww ss jj lo r
 obtain ⟨u,v,n,td,pr,re,_,ez⟩:=udj.uA0C hw hs hH (le_refl JB) x y hy k m reg
  (Empty.elim:Empty->I') br Empty.elim fc F heq height hirr slope inv hirrK total fdeg ord exactOrd
  Empty.elim Empty.elim Empty.elim (fun x=>x.elim) (fun x=>x.elim)
  (fun x=>x.elim) (fun x=>x.elim) e hae
 have deg:=udj.uq4 F (source q T u) s J (fdeg 0) quartic.le td
 refine uAru (W:=W) hw hs x y reg R₀ extra k m b br cover marks
  fc F heq height hirr slope inv fweight hwf quartic ord kreg regF
  u v n deg pr re U S P₀ t p ww ss r ?_
 intro ord
 exact law u td n deg (fun i hi a b hh=>ord i a b (hh.trans_le (high i hi))) ez
end
end ProximityPrize.SubmissionBinaryLower.ub7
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
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
attribute [local irreducible] rankKerD localMoment
open uht
namespace uiv
open ub7.u3Z
section
def uky (q H e β:ℕ):ℤ:=
 (167093300+4840000*(β:ℤ))*e*(460000000*q+2200*H+1)
def ula (q H M dt β:ℕ):ℤ:=
 (1-(β:ℤ))*(1658000*dt+4425000*M)*(460000000*q+2200*H+1)
def uhF (q:ℕ) (W WF:ℤ) (H n₀ n₁ n₃ nᵣ nₑ M dt o d e β:ℕ):ℤ:=
 ueB q (W+11000*e) WF H n₀ n₁ n₃ nᵣ nₑ M dt o d
    + 2*ula q H M dt β-uky q H e β
def wya (d:ℕ):ℕ:=
 if d<=1250 then 16059113970+669486299*d else if d<=3770 then 9062890592+584774038*d else 7123652965+561293197*d
def ugR (t n₀ n₁ n₃ L M dt B o d e β:ℕ):Prop:=
 31698832596176+121346493*n₃+(if 2<=o then wya d else 5571797544*o+542502890*d) <
 100000000*t+130003752*n₀+125922976*n₁+513061465*L+230849054*M+190561562*dt+91946*B+
  (if β=0 then 226996932*e+15568622*dt+41550754*M else 204273130*e)
theorem u7U (q:ℕ) (W WF:ℤ) (H n₀ n₁ n₃ nᵣ nₑ M dt o d e β:ℕ)
  (hp:0<q) (hl:5*q<= H) (hi:H<=42*q)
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
 rcases (show 0<(H:ℤ)-5*q\/0<42*(q:ℤ)-H by omega) with a | a
 ·have:=mul_pos a p1;have:=mul_nonneg h2 p0.le;omega
 ·have:=mul_pos a p0;have:=mul_nonneg h1 p1.le;omega
end
section
theorem u7B
  (t n₀ n₁ n₃ nᵣ nₑ L M dt B o d e β:ℕ)
  (part:n₀+n₁+n₃+nᵣ+nₑ=2097152)
  (bl:β<=1) (pass:ugR t n₀ n₁ n₃ L M dt B o d e β):
  0 < uhF 1 (7200*A48-1+382*(nᵣ:ℤ)+5580*L+1400*n₃+12322*M+8800*dt+B)
    ((t:ℤ)+5242874) (5*1) n₀ n₁ n₃ nᵣ nₑ M dt o d e β:=by
 have nr:(nᵣ:ℤ)=2097152-(n₀:ℤ)-n₁-n₃-nₑ:=by omega
 rcases (show β=0\/β=1 by omega) with rfl|rfl <;>
  norm_num[ugR,uhF,ula,uky,ueB,uhE,uc6,feeRows,A48,slot,wee,wya,ub7.Graph.k76,
   ulu.1,ulu.2,
   ult.1,ult.2,
   ulx.1,ulx.2,
   ulw.1,ulw.2,
   ulv.1,ulv.2,
   ulz.1,ulz.2,
   uly.1,uly.2,
   ul1.1,ul1.2,
   ul0.1,ul0.2,nr] at pass ⊢<;>split_ifs at pass ⊢ <;>omega
theorem u7A
  (t n₀ n₁ n₃ nᵣ nₑ L M dt B o d e β:ℕ)
  (part:n₀+n₁+n₃+nᵣ+nₑ=2097152)
  (bl:β<=1) (pass:ugR t n₀ n₁ n₃ L M dt B o d e β):
  0 < uhF 1 (7200*A48-1+382*(nᵣ:ℤ)+5580*L+1400*n₃+12322*M+8800*dt+B)
    ((t:ℤ)+5242874) (42*1) n₀ n₁ n₃ nᵣ nₑ M dt o d e β:=by
 have nr:(nᵣ:ℤ)=2097152-(n₀:ℤ)-n₁-n₃-nₑ:=by omega
 rcases (show β=0\/β=1 by omega) with rfl|rfl <;>
  norm_num[ugR,uhF,ula,uky,ueB,uhE,uc6,feeRows,A48,slot,wee,wya,ub7.Graph.k76,
   ulu.1,ulu.2,
   ult.1,ult.2,
   ulx.1,ulx.2,
   ulw.1,ulw.2,
   ulv.1,ulv.2,
   ulz.1,ulz.2,
   uly.1,uly.2,
   ul1.1,ul1.2,
   ul0.1,ul0.2,nr] at pass ⊢<;>split_ifs at pass ⊢ <;>omega
end
section
theorem u7D
  (t n₀ n₁ n₃ nᵣ nₑ L M dt B o d e β:ℕ)
  (part:n₀+n₁+n₃+nᵣ+nₑ=2097152)
  (bl:β<=1) (pass:ugR t n₀ n₁ n₃ L M dt B o d e β):
  0 < uhF 2 (7200*A48-1+382*(nᵣ:ℤ)+5580*L+1400*n₃+12322*M+8800*dt+B)
    ((t:ℤ)+5242874) (5*2) n₀ n₁ n₃ nᵣ nₑ M dt o d e β:=by
 have nr:(nᵣ:ℤ)=2097152-(n₀:ℤ)-n₁-n₃-nₑ:=by omega
 rcases (show β=0\/β=1 by omega) with rfl|rfl <;>
  norm_num[ugR,uhF,ula,uky,ueB,uhE,uc6,feeRows,A48,slot,wee,wya,ub7.Graph.k76,
   ulu.1,ulu.2,
   ult.1,ult.2,
   ulx.1,ulx.2,
   ulw.1,ulw.2,
   ulv.1,ulv.2,
   ulz.1,ulz.2,
   uly.1,uly.2,
   ul1.1,ul1.2,
   ul0.1,ul0.2,nr] at pass ⊢<;>split_ifs at pass ⊢ <;>omega
theorem u7C
  (t n₀ n₁ n₃ nᵣ nₑ L M dt B o d e β:ℕ)
  (part:n₀+n₁+n₃+nᵣ+nₑ=2097152)
  (bl:β<=1) (pass:ugR t n₀ n₁ n₃ L M dt B o d e β):
  0 < uhF 2 (7200*A48-1+382*(nᵣ:ℤ)+5580*L+1400*n₃+12322*M+8800*dt+B)
    ((t:ℤ)+5242874) (42*2) n₀ n₁ n₃ nᵣ nₑ M dt o d e β:=by
 have nr:(nᵣ:ℤ)=2097152-(n₀:ℤ)-n₁-n₃-nₑ:=by omega
 rcases (show β=0\/β=1 by omega) with rfl|rfl <;>
  norm_num[ugR,uhF,ula,uky,ueB,uhE,uc6,feeRows,A48,slot,wee,wya,ub7.Graph.k76,
   ulu.1,ulu.2,
   ult.1,ult.2,
   ulx.1,ulx.2,
   ulw.1,ulw.2,
   ulv.1,ulv.2,
   ulz.1,ulz.2,
   uly.1,uly.2,
   ul1.1,ul1.2,
   ul0.1,ul0.2,nr] at pass ⊢<;>split_ifs at pass ⊢ <;>omega
end
section
variable {u₀ u₁:I-> K} {q:ℕ} (f:Model u₀ u₁ q)
def wiG (U:Finset I) (S:Finset K) (P:K-> K[X]) (t:K[X]) (p:Data f U S P t) (β:ℕ):Prop:=
  (Fintype.card (p.Charge 2200 10789 (460000000*q+2200*mixed q f.F) 6390 9761):ℤ)
   + ula q (mixed q f.F) U.card t.natDegree β <=
   slot q (mixed q f.F) (count f.k 0) U.card t.natDegree
theorem u8B (hq:q=1\/q=2) (wfLo:5242874<= f.WF) (U:Finset I) (L dt B o d e β:ℕ) (bl:β<=1)
  (height:mixed q f.F<=42*q) (lower:5*q<= mixed q f.F)
  (nₑ:ℕ) (part:count f.k 0+count f.k 1+count f.k 3+(regular f).card+nₑ=2097152)
  (pass:ugR (f.WF-5242874) (count f.k 0) (count f.k 1) (count f.k 3) L U.card dt B o d e β):
  0< uhF q ((ufJ f U L+8800*dt+B:ℕ):ℤ) f.WF (mixed q f.F)
   (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card nₑ U.card dt o d e β:=by
 have W:((ufJ f U L+8800*dt+B:ℕ):ℤ)=7200*A48-1+382*((regular f).card:ℤ)+5580*L+
   1400*(count f.k 3:ℤ)+12322*U.card+8800*dt+B:=by
  have hc:(three f).card=count f.k 3:=rfl
  unfold ufJ A48
  omega
 rw[W]
 have F:(f.WF:ℤ)=((f.WF-5242874:ℕ):ℤ)+5242874:=by omega
 rw[F]
 apply u7U _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega) lower height
 ·rcases hq with rfl|rfl
  ·exact u7B _ _ _ _ _ _ _ _ _ _ _ _ _ _ part bl pass
  ·exact u7D _ _ _ _ _ _ _ _ _ _ _ _ _ _ part bl pass
 ·rcases hq with rfl|rfl
  ·exact u7A _ _ _ _ _ _ _ _ _ _ _ _ _ _ part bl pass
  ·exact u7C _ _ _ _ _ _ _ _ _ _ _ _ _ _ part bl pass
end
end uiv
end ProximityPrize.SubmissionBinaryLower.ueX
end
end UnitGainShape68
end
section
section UnitBlendLink60
section EarlierProof
set_option maxHeartbeats 1500000
set_option maxRecDepth 6700
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucD.Jet49
open Polynomial ubi ucn
open scoped Classical BigOperators
variable {L:Type} [Field L] [CharP L 2]
variable {g:Curve L} {m:Measure L} {B:ℕ}
namespace Curve.Sect
open Forest
variable (s:g.Sect B)
theorem uD1P (two:s.m 0=2) (k n:ℕ) (z:ℝ):
  s.wpA k n z<=5*s.fee n z+2*max 0 (min (n:ℝ) z-k):=by
 induction n with
 | zero=>simp[wpA,fee]
 | succ j ih=>
  have h:s.wpA k (j+1) z=s.wpA k j z+(wij k j:ℝ)*((s.m j:ℝ)*frac j z):=
   Finset.sum_range_succ _ _
  rw[h,s.fee_step]
  by_cases q:j< k
  ·have h:min ((j+1:ℕ):ℝ) z<= k:=(min_le_left _ _).trans (by exact_mod_cast q:((j+1:ℕ):ℝ)<= k)
   have i:min (j:ℝ) z<= k:=(min_le_left _ _).trans (by exact_mod_cast q.le)
   rw[max_eq_left (sub_nonpos.mpr i)] at ih
   rw[wij,ite_eq_left q,max_eq_left (sub_nonpos.mpr h)]
   norm_num
   linarith
  have e:(k:ℝ)<= j:=by exact_mod_cast (not_lt.mp q)
  rw[wij,ite_eq_right q]
  rcases le_total z (k:ℝ) with lo|hi
  ·rw[min_eq_right (lo.trans e)] at ih
   rw[frac_eq (lo.trans e),min_eq_right (lo.trans (e.trans (by norm_num:(j:ℝ)<=((j+1:ℕ):ℝ))))]
   simpa using ih
  have h₀:=le_min e hi
  have h₁:=le_min (e.trans (by norm_num:(j:ℝ)<=((j+1:ℕ):ℝ))) hi
  rw[max_eq_right (sub_nonneg.mpr h₀)] at ih
  rw[max_eq_right (sub_nonneg.mpr h₁)]
  have lim (l:ℕ):s.m l<=2:=by
   induction l with
   | zero=>omega
   | succ l ih=>simpa using (s.conc (l+1) (Nat.succ_pos l)).trans (by simpa)
  have net:=mul_le_mul_of_nonneg_right (by exact_mod_cast lim j:(s.m j:ℝ)<=2) (frac_nn j z)
  norm_num
  unfold frac at *
  push_cast at *
  linarith
end Curve.Sect
namespace Curve.Forest
variable (p:Forest g B) (f:Factors g m) (s:g.Sect B)
theorem uB7b [Infinite L] (two:s.m 0=2) (slope:2<=s.m 1):
  2<=∑i,frac 1 (m.dist s.P (f.θ i)):=by
 have eq:f.gap s 1=0:=by
  apply (f.nonneg s 1).eq_or_lt.elim Eq.symm
  intro pos
  have bound:=Layer.uiW f (j:=0) {s}
    (by simp;omega) (by simp) s (fun u _=>u.uAuB) pos
  simp only [Nat.zero_add] at bound
  have mem:s∈Layer.children 0 ({s}:Finset (g.Sect B)) s:=Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,rfl⟩
  have low:=Finset.single_le_sum (f:=fun v:g.Sect B=>v.m 1) (fun _ _=>Nat.zero_le _) mem
  omega
 have h:=local_eq f s 1
 have nn:=f.nonneg s 2
 have h2:s.m 1=2:=le_antisymm (by simpa [two] using s.conc 1 (by decide)) slope
 rw[eq,h2] at h
 simp only[Factors.H,Nat.succ_ne_zero,ite_false,add_sub_add_left_eq_sub,
  <-Finset.sum_sub_distrib,mul_zero,add_zero] at h
 unfold frac
 norm_num at h ⊢
 linarith
theorem uCe9 (hp:g.Prim) (two:s.m 0=2) (sas:s∈p.zJq) (i:Fin 4):
 (∑j∈Finset.range B,wij 1 j*p.root m (f.θ i) j)+3*frac 1 (m.dist s.P (f.θ i))<=5*f.F i:=by
 obtain ⟨t,_,best,bnd⟩:=p.qli f 1 i ⟨s,sas⟩
 let z:=m.dist t.P (f.θ i)
 have ord:m.dist s.P (f.θ i)<=z:=best s sas
 by_cases lo:m.dist s.P (f.θ i)<=1
 ·rw[frac_eq (by simpa using lo:m.dist s.P (f.θ i)<=((1:ℕ):ℝ)),mul_zero,add_zero]
  exact bnd.trans (f.VKJ t hp i)
 have pos:1<z:=(lt_of_not_ge lo).trans_le ord
 have key:s.key 0=t.key 0:=(s.keyeq t 0).mpr
   (m.dist_share (θ:=f.θ i) (j:=0) (by norm_num;linarith) (by norm_num;change 0<z;linarith))
 have t2:t.m 0=2:=(s.same_m t key).symm.trans two
 have h:=t.uD1P t2 1 B z
 have v:max 0 (min (B:ℝ) z-1)<=z-1:=max_le (by linarith) (sub_le_sub_right (min_le_right _ _) _)
 have q:t.fee B z+z-1<= f.F i:=f.gain t i (by change 0<z;linarith)
 have ff:frac 1 (m.dist s.P (f.θ i))<=z-1:=by
  unfold frac
  rw[min_eq_left (by norm_num;linarith:((1:ℕ):ℝ)<=m.dist s.P (f.θ i))]
  push_cast
  linarith [min_le_right (2:ℝ) (m.dist s.P (f.θ i))]
 rw[Nat.cast_one] at h
 change _<= t.wpA 1 B z at bnd
 linarith
include f in
theorem umi [Infinite L] (two:s.m 0=2) (slope:2<=s.m 1) (sas:s∈p.zJq) (bn:0<B):
  6+(∑j∈Finset.range B,wij 1 j*∑u∈p.S j,(u.m j)^2)<=5*(resultant g.f g.h 5 4).rootMultiplicity 0:=by
 have vert:(∑u∈p.S 0,(u.m 0:ℝ))<=5:=by
  have h:(∑u∈p.S 0,u.m 0)<=5:=by
   have u:=Sect.head_sum p.hp (p.S 0) (p.row 0).inj
   unfold firstCap at u;split_ifs at u<;>omega
  exact_mod_cast h
 have h:=p.qg0 f 1 p.FUq
 rw[p.qkC f 1 (by decide),ite_eq_left bn,<-Finset.sum_mul] at h
 have v:=mul_le_mul_of_nonneg_right vert f.zero
 have q:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>p.uCe9 f s p.hp two sas i)
 rw[Finset.sum_add_distrib,<-Finset.mul_sum,<-Finset.mul_sum] at q
 have extra:=uB7b f s two slope
 have t:6+(∑j∈Finset.range B,wij 1 j*p.E j)<=5*((resultant g.f g.h 5 4).rootMultiplicity 0:ℝ):=by
  rw[f.many]
  unfold Factors.F at q
  linarith
 unfold E at t
 exact_mod_cast t
end Curve.Forest
end ProximityPrize.SubmissionBinaryLower.ucD.Jet49
end
end EarlierProof
set_option maxHeartbeats 1120000
set_option maxRecDepth 6800
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucH.Push
open Polynomial ubi ucD ucD.Jet49 FifthJet uco uco.Grove
open scoped Classical BigOperators
local notation (priority:=high) "X" =>Polynomial.X
variable {L:Type} [Field L] [CharP L 2] {I:Type}
section
variable [Fintype I]
theorem xku (P Q:I-> L[X]) (M:I-> ℕ) (c:I-> ℝ) (b:ℕ) (bi:∀i,M i<=b):
 (∑i,c i*(∑j,kernel P Q M i j*c j)) = ∑n∈Finset.range b,fee (tie P Q M n) c Finset.univ:=by
 have eq (i:I):c i*(∑j,kernel P Q M i j*c j) =
    ∑n∈Finset.range b,c i*row (tie P Q M n) c i:=by
  rw[<-Finset.mul_sum]
  apply congrArg (c i*·)
  have h (j:I):kernel P Q M i j*c j =
    ∑n∈Finset.range b,if tie P Q M n i j then c j else 0:=by
   rw[znT P Q M i j b (bi i),Finset.sum_mul]
   simp only[ite_mul,one_mul,zero_mul]
  rw[Finset.sum_congr rfl fun j _=>h j,Finset.sum_comm]
  rfl
 rw[Finset.sum_congr rfl fun i _=>eq i,Finset.sum_comm]
 rfl
theorem uBFL {A:Type} (S:Finset A) (r:I-> I-> Prop) [DecidableRel r]
 (sy:∀{i j},r i j-> r j i) (tr:∀{i j k},r i j-> r j k-> r i k)
 (c a:I-> ℝ) (u:A-> ℝ) (set0:Finset I) (cl:∀i∈set0,∀j,r i j-> j∈set0)
 (R:I-> A-> Prop)
 (b:∀i∈set0,a i≠0-> r i i/\∃x∈S,R i x/\u x=a i/\∀j,r i j-> a j=a i)
 (e:∀i∈set0,∀j∈set0,a i≠0-> a j≠0-> ∀x∈S,R i x-> R j x-> r i j):
 0<=(∑x∈S,(u x)^2)+2*(∑i∈set0,c i*a i)+fee r c set0:=by
 classical
 induction set0 using Finset.strongInductionOn generalizing S with
 | _ set0 ih =>
 by_cases h:∃i∈set0,a i≠0
 ·obtain ⟨i,hi,ai⟩:=h
  obtain ⟨ii,x,hx,ix,eq,w⟩:=b i hi ai
  have ss:set0.filter (fun j=>¬r i j) ⊂ set0:=
   ⟨Finset.filter_subset _ _,fun f=>(Finset.mem_filter.mp (f hi)).2 ii⟩
  have d:=ih _ ss (S.erase x) (retained r tr sy i set0 cl) (by
   intro j hj aj
   obtain ⟨hz,hj⟩:=Finset.mem_filter.mp hj
   obtain ⟨jj,y,hy,jy,ey,z⟩:=b j hz aj
   exact ⟨jj,y,Finset.mem_erase.mpr ⟨fun g=>hj (e i hi j hz ai aj x hx ix (g ▸ jy)),hy⟩,jy,ey,z⟩)
    (fun j hj k hk aj ak y hy=>e j (ss.1 hj) k (ss.1 hk) aj ak y (Finset.mem_of_mem_erase hy))
  have v:(∑j∈set0.filter (r i),c j*a j)=row r c i*a i:=by
   have p:set0.filter (r i)=Finset.univ.filter (r i):=by
    ext j;simp only[Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨fun l=>l.2,fun l=>⟨cl i hi j l,l⟩⟩
   rw[p,row,<-Finset.sum_filter,Finset.sum_mul]
   exact Finset.sum_congr rfl fun j hj=>by rw[w _ (Finset.mem_filter.mp hj).2]
  rw[detach r c sy tr set0 cl i hi,<-Finset.sum_filter_add_sum_filter_not set0 (r i) (fun j=>c j*a j),v,
   <-Finset.add_sum_erase S _ hx,eq]
  linarith only[d,sq_nonneg (row r c i+a i)]
 push Not at h
 rw[Finset.sum_eq_zero (s:=set0) (f:=fun i=>c i*a i) (fun i hi=>by rw[h i hi,mul_zero])]
 exact add_nonneg (by positivity) (zed r c sy tr set0 cl)
end
namespace Blend
variable {g:Curve L} {B:ℕ} (p:g.Forest B)
section
def prize (w j:ℕ) (s:g.Sect B):ℕ:=2*s.m j+(if j=0/\s.P.eval 0=0 then w else 0)
def price (w:ℕ) (p:g.Forest B):ℕ:=∑j∈Finset.range B,∑s∈p.S j,(prize w j s)^2
theorem same {w j:ℕ} {s t:g.Sect B} (e:s.key j=t.key j):prize w j s=prize w j t:=by
 rw[prize,prize,s.same_m t e]
 by_cases z:j=0
 ·subst j
  simp only[Curve.Sect.key0,List.cons.injEq,and_true] at e
  rw[e]
 simp[z]
theorem xzU {w:ℕ} (wc:∀s:g.Sect B,s.P.eval 0=0-> w≠0->0<s.m 0) {j:ℕ} (s:g.Sect B)
 (u:prize w j s≠0):0<s.m j:=by
 unfold prize at u
 split at u
 ·obtain ⟨rfl,z⟩:=‹j=0/\s.P.eval 0=0›
  by_cases a:w=0
  ·omega
  exact wc _ z a
 omega
theorem won {w:ℕ} (wc:∀s:g.Sect B,s.P.eval 0=0-> w≠0->0<s.m 0) (s:g.Sect B):
 (∑j∈Finset.range B,prize w j s)=2*s.r+(if s.P.eval 0=0 then w else 0):=by
 have total (n:ℕ):(∑j∈Finset.range n,s.m j)=s.M n:=by
  induction n with
  | zero=>simp
  | succ j ih=>rw[Finset.sum_range_succ,ih,s.step]
 simp only[prize,Finset.sum_add_distrib,<-Finset.mul_sum,total,s.full]
 by_cases pos:0<B
 ·simp[ite_and,Finset.sum_ite_eq',pos]
 have z:=s.rc
 have u:=s.leR (0+1)
 have e:=s.step 0
 rw[s.zero] at e
 have q:=wc s
 have a:Finset.range B=∅:=by rw[show B=0 by omega];rfl
 rw[a,Finset.sum_empty]
 split
 ·rename_i h
  specialize q h
  by_cases a:w=0
  ·omega
  have:=q a;omega
 omega
include p in
theorem priced [Fintype I] (s:I-> g.Sect B) (P Q:I-> L[X]) (M k:I->ℕ) (w:ℕ)
 (pq:∀i,(P i).eval 0≠0\/(Q i).eval 0≠0)
 (wc:∀s:g.Sect B,s.P.eval 0=0-> w≠0-> 0<s.m 0)
 (rel:∀i l j,j<B-> ((s i).key j=(s l).key j↔X^(j+1)∣P i*Q l-Q i*P l))
 (ke:∀i,k i=2*(s i).r+(if (s i).P.eval 0=0 then w else 0)) (cap:∀i,k i<=M i):
 Cover (kernel P Q M) (fun i=>(k i:ℝ)) (price w p):=by
 intro c
 let b:=B+∑i,M i
 have bi (i:I):M i<=b:=Nat.le_add_left_of_le (Finset.single_le_sum
   (f:=M) (fun _ _=>Nat.zero_le _) (Finset.mem_univ _))
 rw[xku P Q M c b bi]
 have h (j:ℕ) (hj:j∈Finset.range B):0<=
    (∑t∈p.S j,(prize w j t:ℝ)^2)+2*(∑i,c i*(prize w j (s i):ℝ))+fee (tie P Q M j) c Finset.univ:=by
  have e:=Finset.mem_range.mp hj
  have live (i:I) (z:(prize w j (s i):ℝ)≠0):0<(s i).m j/\j<M i:=by
   have q:=xzU wc (s i) (j:=j) (by exact_mod_cast z)
   have f:=(CurveBill.live (s i) _ q).trans ((s i).leR _)
   have h:=cap i
   rw[ke] at h
   exact ⟨q,by omega⟩
  refine uBFL (p.S j) (tie P Q M j) (swap P Q M j) (merge P Q M j pq) c
    (fun i=>(prize w j (s i):ℝ)) (fun t=>(prize w j t:ℝ)) _ (fun _ _ _ _=>Finset.mem_univ _)
    (fun i t=>(s i).key j=t.key j) ?_ ?_
  ·intro i _ z
   obtain ⟨q,m⟩:=live i z
   obtain ⟨t,ht,eq⟩:=(p.row j).cover _ q
   refine ⟨⟨m,m,(rel i i j e).mp rfl⟩,t,ht,eq.symm,by rw[same eq],?_⟩
   intro l hl
   rw[same ((rel i l j e).mpr hl.2.2)]
  intro i _ l _ ai al t _ eq el
  exact ⟨(live i ai).2,(live l al).2,(rel i l j e).mp (eq.trans el.symm)⟩
 have bill:=Finset.sum_nonneg h
 rw[Finset.sum_add_distrib,Finset.sum_add_distrib,<-Finset.mul_sum,Finset.sum_comm (s:=Finset.range B)
    (f:=fun j i=>c i*(prize w j (s i):ℝ))] at bill
 have kt (i:I):(∑j∈Finset.range B,c i*(prize w j (s i):ℝ))=c i*(k i:ℝ):=by
  rw[<-Finset.mul_sum,ke,<-won wc,Nat.cast_sum]
 simp_rw[kt] at bill
 unfold price
 push_cast
 refine bill.trans (add_le_add_right ?_ _)
 exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_add_right B _))
  (fun j _ _=>zed (tie P Q M j) c (swap P Q M j) (merge P Q M j pq) _ (fun _ _ _ _=>Finset.mem_univ _))
end
section
def qcz (grid:Bool) (n:ℕ):ℕ:=if grid=false\/n=0 then 0 else if n<=2 then 2 else 4
noncomputable def allowance (grid:Bool) (n:ℕ):ℕ:=if grid=false\/n=0 then 0 else if n<=2 then 12 else if n=3 then 56 else if n=4 then 74 else 16+16*n
def core (p:g.Forest B):ℕ:=∑j∈Finset.range B,∑s∈p.S j,(s.m j)^2
variable {grid off:Bool} {n:ℕ} (u:Scene.inputs g grid n off)
include u in
theorem may (s:g.Sect B) (z:s.P.eval 0=0) (nz:qcz grid n≠0):0<s.m 0:=by
 have lo:grid=true/\n≠0:=by cases grid<;>simp[qcz] at nz ⊢<;>split_ifs at nz<;>simp_all
 rw[(u.2.2.2 lo.1).1.first s z]
 exact Nat.pos_of_ne_zero lo.2
theorem VDg (w:ℕ):price w p=4*core p+
  ∑s∈p.S 0,if s.P.eval 0=0 then 4*s.m 0*w+w^2 else 0:=by
 have pay (s:g.Sect B) (j:ℕ):(prize w j s)^2=4*(s.m j)^2+
      (if j=0 then if s.P.eval 0=0 then 4*s.m 0*w+w^2 else 0 else 0):=by
  unfold prize
  split_ifs<;>simp_all<;>ring
 simp only[price,core,pay,Finset.sum_add_distrib,<-Finset.mul_sum]
 by_cases nz:0<B
 ·congr 1
  rw[Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr nz)]
  ·simp
  intro j _ ne;simp[ne]
 have le:p.S 0=∅:=by
  apply Finset.eq_empty_of_forall_notMem
  intro s hs
  have a:=(CurveBill.live s 0 ((p.row 0).pos _ hs)).trans ((s.leR _).trans s.rc)
  omega
 have h:Finset.range B=∅:=by rw[show B=0 by omega];rfl
 simp[le,h]
open Curve.Forest
variable {m:Measure L} (F:Factors g m)
include F in
theorem basic [Infinite L]:core p<=(resultant g.f g.h 5 4).rootMultiplicity 0:=by
 apply (Nat.mul_le_mul_left_iff (show 0<5 by decide)).mp
 apply le_trans _ (p.Xh0 F)
 rw[core,Finset.mul_sum]
 apply Finset.sum_le_sum
 intro j _
 exact Nat.mul_le_mul_right _ (by unfold wij;split<;>decide)
include F u in
theorem reduced [Infinite L] (s:g.Sect B) (hs:s∈p.S 0) (fit:s.P.eval 0=0)
 (gg:grid=true) (eq:n=3):
 core p+2<=(resultant g.f g.h 5 4).rootMultiplicity 0:=by
 subst n grid
 have A:whM true s.P=true:=by simp[whM,fit]
 have st:=zgI u s A (wjz u s A)
 have co:=(u.2.2.2 rfl).1
 have z:=p.uAsQ F s st hs fit co.pf co.ph
 have bn:1<B:=by have:=st.bds.1;have:=s.rc;omega
 have zz:(∑t∈p.uwh s,(t.m 1)^2)<=∑t∈p.S 1,(t.m 1)^2:=
  Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
 have extra:5*core p+(∑t∈p.S 1,(t.m 1)^2) <=
    ∑j∈Finset.range B,wij 1 j*(∑t∈p.S j,(t.m j)^2):=by
  rw[core,Finset.mul_sum]
  let c:=fun j=>∑t∈p.S j,(t.m j)^2
  have e:(∑j∈Finset.range B,if j=1 then c j else 0)=c 1:=by simp[bn]
  change (∑j∈Finset.range B,5*c j)+c 1<=_
  rw[<-e,<-Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  change 5*c j+_<=_*c j
  unfold wij
  split_ifs<;>omega
 omega
include F u in
theorem cost [Infinite L] (dbl:¬(grid=true/\n=2)) (quad:¬(grid=true/\n=4)):price (qcz grid n) p<=
     4*(resultant g.f g.h 5 4).rootMultiplicity 0+allowance grid n:=by
 have b:=basic p F
 rw[VDg]
 by_cases hit:∃s∈p.S 0,s.P.eval 0=0
 ·obtain ⟨s,hs,h⟩:=hit
  rw[Finset.sum_eq_single_of_mem s hs,if_pos h]
  ·cases grid
   ·simp[qcz,allowance];omega
   rw[(u.2.2.2 rfl).1.first s h]
   have nq:n≠4:=fun e=>quad ⟨rfl,e⟩
   have dn:n≠2:=fun e=>dbl ⟨rfl,e⟩
   by_cases e:n=3
   ·have:=reduced p u F s hs h rfl e
    rw[e];norm_num[allowance,qcz];omega
   simp only[allowance,qcz,Bool.true_eq_false,false_or]
   split_ifs<;>omega
  intro t ht ne
  apply if_neg
  intro z
  exact ne ((p.row 0).inj ht hs (by simp only[t.key0,s.key0,z,h]))
 push Not at hit
 rw[Finset.sum_eq_zero (fun t ht=>if_neg (hit _ ht))]
 omega
end
section
open Curve.Forest
variable {off:Bool} (w:Stands g B true 2 off)
def whB (j:ℕ) (s:g.Sect B):ℕ:=
 2*s.m j+(if j<=1/\s.P.eval 0=0 then 1 else 0)
def zc4:ℕ:=∑j∈Finset.range B,∑s∈w.all j,(whB j s)^2
theorem zSL {j:ℕ} {s t:g.Sect B} (e:s.key j=t.key j):
 whB j s=whB j t:=by
 rw[whB,whB,s.same_m t e,Stands.zju e]
include w in
theorem qXc (s:g.Sect B):
 (∑j∈Finset.range B,whB j s)=2*s.r+(if s.P.eval 0=0 then 2 else 0):=by
 have total (n:ℕ):(∑j∈Finset.range n,s.m j)=s.M n:=by
  induction n with
  | zero=>simp
  | succ j ih=>rw[Finset.sum_range_succ,ih,s.step]
 simp only[whB,Finset.sum_add_distrib,<-Finset.mul_sum,total,s.full]
 by_cases fit:s.P.eval 0=0
 ·have step:2<=B:=by
   have:=(w.u.2.2.2 rfl).1.first s fit
   have:=s.step 0
   have:=s.leR (0+1)
   have:=s.rc
   omega
  have h (j:ℕ):(if j<=1/\s.P.eval 0=0 then 1 else 0:ℕ)=
    (if j=0 then 1 else 0)+(if j=1 then 1 else 0):=by simp only [fit,and_true];split_ifs<;>omega
  simp_rw[h,Finset.sum_add_distrib]
  simp [Finset.sum_ite_eq',fit,show 0<B by omega,show 1<B by omega]
 simp[fit]
theorem qlv (j:ℕ):
 (∑s∈w.all j,(whB j s)^2) =
 4*(∑s∈w.p.S j,(s.m j)^2)+
   ∑s∈w.whb j,if j<=1 then 4*s.m j+1 else 0:=by
 have r (s:g.Sect B):(whB j s)^2 =
   4*(s.m j)^2+(if whM true s.P=true then (if j<=1 then 4*s.m j+1 else 0) else 0):=by
  simp only[whB,whM,Bool.true_and,decide_eq_true_eq]
  by_cases h:j<=1<;>by_cases k:s.P.eval 0=0<;>simp [h,k]<;>ring
 simp only[Stands.whb,Finset.sum_filter,r,Finset.sum_add_distrib,<-Finset.mul_sum]
 have e:(∑s∈w.all j,(s.m j)^2)=∑s∈w.p.S j,(s.m j)^2:=by
  rw[Stands.all,Finset.sum_union (w.disj j),Finset.sum_eq_zero
   (s:=w.added j) (f:=fun s=>(s.m j)^2) (fun s h=>by rw[(w.zero j s h).1];decide),add_zero]
 rw[e]
def zcf:ℕ:=if 1<B/\0<(∑s∈w.p.S 1,(s.m 1)^2) then (if ∃u∈w.whb 1,2<=u.m 1 then 2 else 1) else 0
theorem zJW (j:ℕ) (hj:j∈Finset.range B):
 (∑s∈w.whb j,if j<=1 then 4*s.m j+1 else 0)<=
    (if j=0 then 9 else 0)+(if j=1 then 3+4*zcf w else 0):=by
 have z:∀s∈w.whb j,s.P.eval 0=0:=by
  intro s hs
  simpa [whM] using (Finset.mem_filter.mp hs).2
 have inj:Set.InjOn (fun s:g.Sect B=>s.key j) ↑(w.whb j):=by
  intro s hs t ht
  exact w.unique _ (Finset.mem_filter.mp hs).1 (Finset.mem_filter.mp ht).1
 rcases lt_trichotomy j 1 with k|rfl|k
 ·obtain rfl:j=0:=by omega
  by_cases ne:(w.whb 0).Nonempty
  ·obtain ⟨s,hs⟩:=ne
   rw[Finset.sum_eq_single_of_mem s hs]
   ·rw[(w.u.2.2.2 rfl).1.first s (z _ hs)]
    norm_num
   intro t ht h
   exact (h (inj ht hs (by simp [Curve.Sect.key0,z _ hs,z _ ht]))).elim
  simp [Finset.not_nonempty_iff_eq_empty.mp ne]
 ·have slope:=Curve.uBNy (w.u.2.2.2 rfl).1 (w.whb 1) z inj
  simp only[Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,mul_one] at slope
  simp only[le_refl,ite_true,one_ne_zero,ite_false,zero_add,Finset.sum_add_distrib,
   <-Finset.mul_sum,Finset.sum_const,smul_eq_mul,mul_one]
  by_cases s:(w.whb 1).Nonempty
  ·have card:=Finset.card_pos.mpr s
   by_cases a:∃u∈w.whb 1,0<u.m 1
   ·obtain ⟨u,hu,pos⟩:=a
    have hp:u∈w.p.S 1:=(Finset.mem_union.mp (Finset.mem_filter.mp hu).1).resolve_right
     (fun h=>pos.ne' (w.zero 1 u h).1)
    have pp:0<(∑s∈w.p.S 1,(s.m 1)^2):=
     (pow_pos pos 2).trans_le (Finset.single_le_sum (f:=fun s:g.Sect B=>(s.m 1)^2)
       (fun _ _=>Nat.zero_le _) hp)
    rw[zcf,if_pos ⟨Finset.mem_range.mp hj,pp⟩]
    split
    ·omega
    next small =>
     push Not at small
     have each:(∑v∈w.whb 1,v.m 1)<=(w.whb 1).card:=by
      simpa using Finset.sum_le_sum (s:=w.whb 1) (f:=fun v=>v.m 1) (g:=fun _=>1)
       (fun v hv=>show v.m 1<=1 by have:=small v hv;omega)
     omega
   push Not at a
   have em:(∑s∈w.whb 1,s.m 1)=0:=Finset.sum_eq_zero fun u hu=>by have:=a u hu;omega
   omega
  simp [Finset.not_nonempty_iff_eq_empty.mp s]
 simp [not_le.mpr k]
theorem qLZ [Infinite L] {m:Measure L} (F:Factors g m):
 zc4 w<=4*(resultant g.f g.h 5 4).rootMultiplicity 0+12:=by
 let R:=(resultant g.f g.h 5 4).rootMultiplicity 0
 let a (j:ℕ):=∑s∈w.p.S j,(s.m j)^2
 have eq:(∑j∈Finset.range B,if j=1 then a j else 0)=(if 1<B then a 1 else 0):=by
  simp [Finset.sum_ite_eq']
 have hbase:5*core w.p+(if 1<B then a 1 else 0)<=
   ∑j∈Finset.range B,wij 1 j*∑u∈w.p.S j,(u.m j)^2:=by
  rw[core,Finset.mul_sum,<-eq,<-Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  change 5*a j+_<=_*a j
  unfold wij
  split_ifs<;>omega
 have b:=hbase.trans (w.p.Xh0 F)
 have k:core w.p+zcf w<=R:=by
  change 5*core w.p+(if 1<B then a 1 else 0)<=5*R at b
  unfold zcf
  change core w.p+(if 1<B/\0<a 1 then (if ∃u∈w.whb 1,2<=u.m 1 then 2 else 1) else 0)<=R
  split
  next test =>
   split
   next big =>
    obtain ⟨s,hs,sl⟩:=big
    have hp:s∈w.p.S 1:=(Finset.mem_union.mp (Finset.mem_filter.mp hs).1).resolve_right
     (fun h=>by have:=(w.zero 1 s h).1;omega)
    have fit:s.P.eval 0=0:=by simpa[whM] using (Finset.mem_filter.mp hs).2
    have two:s.m 0=2:=(w.u.2.2.2 rfl).1.first s fit
    have sa:s∈w.p.zJq:=Finset.mem_biUnion.mpr ⟨1,Finset.mem_range.mpr test.1,hp⟩
    have ds:=w.p.umi F s two sl sa (by omega)
    have hl:4<=a 1:=by
     have v:=Finset.single_le_sum (f:=fun u:g.Sect B=>(u.m 1)^2) (fun _ _=>Nat.zero_le _) hp
     exact le_trans (show 4<=(s.m 1)^2 by simpa using Nat.pow_le_pow_left sl 2) v
    change 6+_<=5*R at ds
    simp only [if_pos test.1] at hbase
    omega
   rw[if_pos test.1] at b
   omega
  split at b<;>omega
 have u:=Finset.sum_le_sum (zJW w)
 rw[Finset.sum_add_distrib] at u
 simp only[Finset.sum_ite_eq',Finset.mem_range] at u
 unfold zc4
 simp only[qlv,Finset.sum_add_distrib,<-Finset.mul_sum]
 unfold core at k
 change _<=4*R+12
 unfold zcf at *
 split_ifs at *<;>omega
theorem qnw [Fintype I] (s:I-> g.Sect B) (P Q:I-> L[X]) (M k:I->ℕ)
 (pq:∀i,(P i).eval 0≠0\/(Q i).eval 0≠0)
 (rel:∀i l j,j<B-> ((s i).key j=(s l).key j↔X^(j+1)∣P i*Q l-Q i*P l))
 (ke:∀i,k i=2*(s i).r+(if (s i).P.eval 0=0 then 2 else 0)) (cap:∀i,k i<=M i)
 (cov:w.cover (Finset.univ.image s)):
 Cover (kernel P Q M) (fun i=>(k i:ℝ)) (zc4 w):=by
 intro c
 let b:=B+∑i,M i
 have bi (i:I):M i<=b:=Nat.le_add_left_of_le (Finset.single_le_sum
   (f:=M) (fun _ _=>Nat.zero_le _) (Finset.mem_univ _))
 rw[xku P Q M c b bi]
 have h (j:ℕ) (hj:j∈Finset.range B):0<=
    (∑t∈w.all j,(whB j t:ℝ)^2)+2*(∑i,c i*(whB j (s i):ℝ))+fee (tie P Q M j) c Finset.univ:=by
  have e:=Finset.mem_range.mp hj
  have live (i:I) (z:(whB j (s i):ℝ)≠0):
      (∃t∈w.all j,t.key j=(s i).key j)/\j<M i:=by
   have h:=cap i
   rw[ke] at h
   by_cases pos:0<(s i).m j
   ·obtain ⟨t,ht,eq⟩:=(w.p.row j).cover _ pos
    have f:=(CurveBill.live (s i) _ pos).trans ((s i).leR _)
    exact ⟨⟨t,Finset.mem_union_left _ ht,eq⟩,by omega⟩
   have a:whB j (s i)≠0:=by exact_mod_cast z
   unfold whB at a
   split at a
   case isFalse=>omega
   rename_i ok
   have first:=(w.u.2.2.2 rfl).1.first (s i) ok.2
   have key:whM true (s i).P=true:=by simp [whM,ok.2]
   have jl:j=1:=by by_contra neq;rw[show j=0 by omega] at pos;omega
   obtain ⟨t,ht,eq⟩:=cov (s i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
     j (by omega) key (.inr ⟨jl,.inr rfl⟩)
   rw[if_pos ok.2] at h
   exact ⟨⟨t,Finset.mem_union_right _ ht,eq⟩,by omega⟩
  refine uBFL (w.all j) (tie P Q M j) (swap P Q M j) (merge P Q M j pq) c
    (fun i=>(whB j (s i):ℝ)) (fun t=>(whB j t:ℝ)) _ (fun _ _ _ _=>Finset.mem_univ _)
    (fun i t=>(s i).key j=t.key j) ?_ ?_
  ·intro i _ z
   obtain ⟨⟨t,ht,eq⟩,m⟩:=live i z
   refine ⟨⟨m,m,(rel i i j e).mp rfl⟩,t,ht,eq.symm,by rw[zSL eq],?_⟩
   intro l hl
   rw[zSL ((rel i l j e).mpr hl.2.2)]
  intro i _ l _ ai al t _ eq el
  exact ⟨(live i ai).2,(live l al).2,(rel i l j e).mp (eq.trans el.symm)⟩
 have bill:=Finset.sum_nonneg h
 rw[Finset.sum_add_distrib,Finset.sum_add_distrib,<-Finset.mul_sum,Finset.sum_comm (s:=Finset.range B)
    (f:=fun j i=>c i*(whB j (s i):ℝ))] at bill
 have kt (i:I):(∑j∈Finset.range B,c i*(whB j (s i):ℝ))=c i*(k i:ℝ):=by
  rw[<-Finset.mul_sum,ke,<-qXc w,Nat.cast_sum]
 simp_rw[kt] at bill
 unfold zc4
 push_cast
 refine bill.trans (add_le_add_right ?_ _)
 exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_add_right B _))
  (fun j _ _=>zed (tie P Q M j) c (swap P Q M j) (merge P Q M j pq) _ (fun _ _ _ _=>Finset.mem_univ _))
end
section
open Curve.Forest
variable {off:Bool} (w:Stands g B true 4 off)
def wjA (j:ℕ) (s:g.Sect B):ℕ:=
 2*s.m j+(if j<=1/\s.P.eval 0=0 then (if j=0 then 3 else 1) else 0)
def zmP:ℕ:=∑j∈Finset.range B,∑s∈w.all j,(wjA j s)^2
theorem qzq {j:ℕ} {s t:g.Sect B} (e:s.key j=t.key j):
 wjA j s=wjA j t:=by
 rw[wjA,wjA,s.same_m t e,Stands.zju e]
include w in
theorem jzr (s:g.Sect B):
 (∑j∈Finset.range B,wjA j s)=2*s.r+(if s.P.eval 0=0 then 4 else 0):=by
 have total (n:ℕ):(∑j∈Finset.range n,s.m j)=s.M n:=by
  induction n with
  | zero=>simp
  | succ j ih=>rw[Finset.sum_range_succ,ih,s.step]
 simp only[wjA,Finset.sum_add_distrib,<-Finset.mul_sum,total,s.full]
 by_cases fit:s.P.eval 0=0
 ·have step:2<=B:=by
   have:=(w.u.2.2.2 rfl).1.first s fit
   have:=s.step 0
   have:=s.leR (0+1)
   have:=s.rc
   omega
  have h (j:ℕ):(if j<=1/\s.P.eval 0=0 then (if j=0 then 3 else 1) else 0:ℕ)=
    (if j=0 then 3 else 0)+(if j=1 then 1 else 0):=by simp only [fit,and_true];split_ifs<;>omega
  simp_rw[h,Finset.sum_add_distrib]
  simp [Finset.sum_ite_eq',fit,show 0<B by omega,show 1<B by omega]
 simp[fit]
theorem qLU (j:ℕ):
 (∑s∈w.all j,(wjA j s)^2) =
 4*(∑s∈w.p.S j,(s.m j)^2)+
   ∑s∈w.whb j,if j<=1 then (if j=0 then 12*s.m j+9 else 4*s.m j+1) else 0:=by
 have r (s:g.Sect B):(wjA j s)^2 =
   4*(s.m j)^2+(if whM true s.P=true then (if j<=1 then (if j=0 then 12*s.m j+9 else 4*s.m j+1) else 0) else 0):=by
  simp only[wjA,whM,Bool.true_and,decide_eq_true_eq]
  by_cases e:j=0<;>by_cases h:j<=1<;>by_cases k:s.P.eval 0=0<;>simp [e,h,k]<;>ring
 simp only[Stands.whb,Finset.sum_filter,r,Finset.sum_add_distrib,<-Finset.mul_sum]
 have e:(∑s∈w.all j,(s.m j)^2)=∑s∈w.p.S j,(s.m j)^2:=by
  rw[Stands.all,Finset.sum_union (w.disj j),Finset.sum_eq_zero
   (s:=w.added j) (f:=fun s=>(s.m j)^2) (fun s h=>by rw[(w.zero j s h).1];decide),add_zero]
 rw[e]
theorem qag (j:ℕ) (hj:j∈Finset.range B):
 (∑s∈w.whb j,if j<=1 then (if j=0 then 12*s.m j+9 else 4*s.m j+1) else 0)<=
    (if j=0 then 57 else 0)+(if j=1 then 17 else 0):=by
 have z:∀s∈w.whb j,s.P.eval 0=0:=by
  intro s hs
  simpa [whM] using (Finset.mem_filter.mp hs).2
 have inj:Set.InjOn (fun s:g.Sect B=>s.key j) ↑(w.whb j):=by
  intro s hs t ht
  exact w.unique _ (Finset.mem_filter.mp hs).1 (Finset.mem_filter.mp ht).1
 rcases lt_trichotomy j 1 with k|rfl|k
 ·obtain rfl:j=0:=by omega
  by_cases ne:(w.whb 0).Nonempty
  ·obtain ⟨s,hs⟩:=ne
   rw[Finset.sum_eq_single_of_mem s hs]
   ·rw[(w.u.2.2.2 rfl).1.first s (z _ hs)]
    norm_num
   intro t ht h
   exact (h (inj ht hs (by simp [Curve.Sect.key0,z _ hs,z _ ht]))).elim
  simp [Finset.not_nonempty_iff_eq_empty.mp ne]
 ·have slope:=Curve.uDa6 (w.u.2.2.2 rfl).1 (w.whb 1) z inj
  simp only[Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,mul_one] at slope
  simp only[le_refl,ite_true,one_ne_zero,ite_false,zero_add,Finset.sum_add_distrib,
   <-Finset.mul_sum,Finset.sum_const,smul_eq_mul,mul_one]
  by_cases s:(w.whb 1).Nonempty
  ·have card:=Finset.card_pos.mpr s
   split at slope<;>omega
  simp [Finset.not_nonempty_iff_eq_empty.mp s]
 simp [not_le.mpr k]
theorem xBM [Infinite L] {m:Measure L} (F:Factors g m):
 zmP w<=4*(resultant g.f g.h 5 4).rootMultiplicity 0+74:=by
 have k:=basic w.p F
 have u:=Finset.sum_le_sum (qag w)
 rw[Finset.sum_add_distrib] at u
 simp only[Finset.sum_ite_eq',Finset.mem_range] at u
 unfold zmP
 simp only[qLU,Finset.sum_add_distrib,<-Finset.mul_sum]
 unfold core at k
 split_ifs at u<;>omega
theorem qIM [Fintype I] (s:I-> g.Sect B) (P Q:I-> L[X]) (M k:I->ℕ)
 (pq:∀i,(P i).eval 0≠0\/(Q i).eval 0≠0)
 (rel:∀i l j,j<B-> ((s i).key j=(s l).key j↔X^(j+1)∣P i*Q l-Q i*P l))
 (ke:∀i,k i=2*(s i).r+(if (s i).P.eval 0=0 then 4 else 0)) (cap:∀i,k i<=M i)
 (cov:w.cover (Finset.univ.image s)):
 Cover (kernel P Q M) (fun i=>(k i:ℝ)) (zmP w):=by
 intro c
 let b:=B+∑i,M i
 have bi (i:I):M i<=b:=Nat.le_add_left_of_le (Finset.single_le_sum
   (f:=M) (fun _ _=>Nat.zero_le _) (Finset.mem_univ _))
 rw[xku P Q M c b bi]
 have h (j:ℕ) (hj:j∈Finset.range B):0<=
    (∑t∈w.all j,(wjA j t:ℝ)^2)+2*(∑i,c i*(wjA j (s i):ℝ))+fee (tie P Q M j) c Finset.univ:=by
  have e:=Finset.mem_range.mp hj
  have live (i:I) (z:(wjA j (s i):ℝ)≠0):
      (∃t∈w.all j,t.key j=(s i).key j)/\j<M i:=by
   have h:=cap i
   rw[ke] at h
   by_cases pos:0<(s i).m j
   ·obtain ⟨t,ht,eq⟩:=(w.p.row j).cover _ pos
    have f:=(CurveBill.live (s i) _ pos).trans ((s i).leR _)
    exact ⟨⟨t,Finset.mem_union_left _ ht,eq⟩,by omega⟩
   have a:wjA j (s i)≠0:=by exact_mod_cast z
   unfold wjA at a
   split at a
   case isFalse=>omega
   rename_i ok
   have first:=(w.u.2.2.2 rfl).1.first (s i) ok.2
   have key:whM true (s i).P=true:=by simp [whM,ok.2]
   have jl:j=1:=by by_contra neq;rw[show j=0 by omega] at pos;omega
   obtain ⟨t,ht,eq⟩:=cov (s i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
     j (by omega) key (.inr ⟨jl,.inl rfl⟩)
   rw[if_pos ok.2] at h
   exact ⟨⟨t,Finset.mem_union_right _ ht,eq⟩,by omega⟩
  refine uBFL (w.all j) (tie P Q M j) (swap P Q M j) (merge P Q M j pq) c
    (fun i=>(wjA j (s i):ℝ)) (fun t=>(wjA j t:ℝ)) _ (fun _ _ _ _=>Finset.mem_univ _)
    (fun i t=>(s i).key j=t.key j) ?_ ?_
  ·intro i _ z
   obtain ⟨⟨t,ht,eq⟩,m⟩:=live i z
   refine ⟨⟨m,m,(rel i i j e).mp rfl⟩,t,ht,eq.symm,by rw[qzq eq],?_⟩
   intro l hl
   rw[qzq ((rel i l j e).mpr hl.2.2)]
  intro i _ l _ ai al t _ eq el
  exact ⟨(live i ai).2,(live l al).2,(rel i l j e).mp (eq.trans el.symm)⟩
 have bill:=Finset.sum_nonneg h
 rw[Finset.sum_add_distrib,Finset.sum_add_distrib,<-Finset.mul_sum,Finset.sum_comm (s:=Finset.range B)
    (f:=fun j i=>c i*(wjA j (s i):ℝ))] at bill
 have kt (i:I):(∑j∈Finset.range B,c i*(wjA j (s i):ℝ))=c i*(k i:ℝ):=by
  rw[<-Finset.mul_sum,ke,<-jzr w,Nat.cast_sum]
 simp_rw[kt] at bill
 unfold zmP
 push_cast
 refine bill.trans (add_le_add_right ?_ _)
 exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_add_right B _))
  (fun j _ _=>zed (tie P Q M j) c (swap P Q M j) (merge P Q M j pq) _ (fun _ _ _ _=>Finset.mem_univ _))
end
end Blend
namespace Blend
local notation "Fr" =>FractionRing L[X]
local notation "φ" =>algebraMap L[X] Fr
local notation "V("y")" =>eval₂RingHom φ y
variable {g:Curve L} {B:ℕ}
theorem compat (s:I-> g.Sect B) (P Q:I-> L[X]) (y:I-> Fr) (z:L[X])
 (qn:∀i,(Q i).eval 0≠0) (rep:∀i,φ (Q i)*y i=φ (P i))
 (apx:∀i,high (8*B+100) (y i-φ (z+(s i).P)))
 (i l:I) (j:ℕ) (jl:j<B):
 (s i).key j=(s l).key j↔X^(j+1)∣P i*Q l-Q i*P l:=by
 have a:=((apx i).sub (apx l)).down (show j+1<=8*B+100 by omega)
 have u:high (j+1) ((y i-y l)-φ ((s i).P-(s l).P)):=by
  convert a using 1
  simp only[map_add,map_sub]
  ring
 have sq:φ (P i*Q l-Q i*P l)=φ (Q i*Q l)*(y i-y l):=by
  rw[map_sub,map_mul,map_mul,map_mul,<-rep,<-rep];ring
 rw[(s i).keyeq,<-CharTwo.sub_eq_add]
 constructor
 ·intro e
  have h:=u.add (hpoly e)
  rw[sub_add_cancel] at h
  apply unpoly
  rw[sq]
  exact ((high.basic _).mul h).down (by omega)
 intro e
 have b:high (j+1) (y i-y l):=by
  apply divreg (Q:=Q i*Q l) (by rw[eval_mul];exact mul_ne_zero (qn _) (qn _))
  rw[<-sq];exact hpoly e
 have t:=b.sub u
 rw[sub_sub_cancel] at t
 exact unpoly t
theorem span [Fintype I] [Infinite L] {grid off:Bool} {n:ℕ}
 (u:Scene.inputs g grid n off) (s:I-> g.Sect B) (P Q:I-> L[X]) (y:I-> Fr) (z:L[X])
 (qn:∀i,(Q i).eval 0≠0) (rep:∀i,φ (Q i)*y i=φ (P i))
 (apx:∀i,high (8*B+100) (y i-φ (z+(s i).P)))
 (M k:I->ℕ) (ke:∀i,k i=2*(s i).r+(if (s i).P.eval 0=0 then qcz grid n else 0))
 (cap:∀i,k i<=M i) (b:ℝ)
 (top:4*((resultant g.f g.h 5 4).rootMultiplicity 0:ℝ)+allowance grid n<=b):
 Cover (kernel P Q M) (fun i=>(k i:ℝ)) b:=by
 have ⟨an,hp,rn,_⟩:=u
 obtain ⟨m,mz⟩:=uqR L
 obtain ⟨F⟩:=uAE7 g m mz an rn
 let p:=g.plant B hp
 by_cases dbl:grid=true/\n=2
 ·obtain ⟨rfl,rfl⟩:=dbl
  obtain ⟨w,_,cov⟩:=Stands.selects p u (Finset.univ.image s)
  have l:(zc4 w:ℝ)<=4*((resultant g.f g.h 5 4).rootMultiplicity 0:ℝ)+12:=
   by exact_mod_cast qLZ w F
  intro c
  refine le_trans (qnw w s P Q M k (fun i=>Or.inr (qn i))
   (compat s P Q y z qn rep apx) ke cap cov c) ?_
  norm_num[allowance] at top
  exact add_le_add_left (add_le_add_left (l.trans top) _) _
 by_cases quad:grid=true/\n=4
 ·obtain ⟨rfl,rfl⟩:=quad
  obtain ⟨w,_,cov⟩:=Stands.selects p u (Finset.univ.image s)
  have l:(zmP w:ℝ)<=4*((resultant g.f g.h 5 4).rootMultiplicity 0:ℝ)+74:=
   by exact_mod_cast xBM w F
  intro c
  refine le_trans (qIM w s P Q M k (fun i=>Or.inr (qn i))
   (compat s P Q y z qn rep apx) ke cap cov c) ?_
  norm_num[allowance] at top
  exact add_le_add_left (add_le_add_left (l.trans top) _) _
 have l:(price (qcz grid n) p:ℝ)<=4*((resultant g.f g.h 5 4).rootMultiplicity 0:ℝ)+allowance grid n:=
  by exact_mod_cast cost p u F dbl quad
 intro c
 refine le_trans (priced p s P Q M k _ (fun i=>Or.inr (qn i)) (may u)
  (compat s P Q y z qn rep apx) ke cap c) ?_
 exact add_le_add_left (add_le_add_left (l.trans top) _) _
end Blend
end ProximityPrize.SubmissionBinaryLower.ucH.Push
end
end UnitBlendLink60
section UnitBlendStamp60
section
namespace ProximityPrize.SubmissionBinaryLower.ucD.uc3
open Polynomial ucn ubi ubY ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47 ubQ.ub2 ubQ.ub2.ubr
open scoped Classical BigOperators
set_option maxHeartbeats 1850000
set_option maxRecDepth 6300
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "L" =>AlgebraicClosure K
local notation (priority:=high) "X" =>Polynomial.X
noncomputable section
variable {D:ubN}
open Jet49
open ucH.uco.Grove ucH.uco.ufD
local notation "φ" =>algebraMap K[X] (FractionRing K[X])
local notation "ψ" =>algebraMap L[X] (FractionRing L[X])
open ubQ ucH FifthJet ucH.uco
open Twin.Cool.Link.Root
namespace ugI
local notation "EL" =>FractionRing L[X]
local notation "V("y")" =>eval₂RingHom ψ y
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
variable {d:Hasse (FractionRing K[X])} (N:Native (F:=K) d)
local notation "EK" =>FractionRing K[X]
local notation "E("y")" =>eval₂RingHom φ y
open ucH.uco.ug1
open ucH.Push
open ucH.Push.Blend
def uma (D:ubN) (i:I):ℕ:=if D.k i=0 then 0 else if D.k i=1 then 2 else 4
def u5u (D:ubN) (i:I):ℕ:=if D.k i=0 then 0 else if D.k i=1 then 12 else
  if D.k i=3 then 96 else if utl D i then 74 else 56
def uvq (D:ubN):L->ℕ:=Function.extend x (uma D) (fun _=>0)
def ur3 (D:ubN):L->ℕ:=Function.extend x (u5u D) (fun _=>0)
def u3w (D:ubN):L->L:=Function.extend x (y D) (fun _=>0)
def qqd (v:L):K[X]→+*L[X]:=(shifted v).comp (mapRingHom ι)
theorem uAmz (j:I) (m:ℕ) (u:K[X]):
  X^m∣qqd (x j) u↔(X-C (BinaryIRSProfile.domain j))^m∣u:=by
 change X^m∣taylor (ι (BinaryIRSProfile.domain j)) (u.map ι)↔_
 rw[uqU,<-Polynomial.map_dvd_map' ι (x:=(X-C (BinaryIRSProfile.domain j))^m)]
 simp only[Polynomial.map_pow,Polynomial.map_sub,map_X,map_C]
theorem uBPT (D:ubN) (v:L):
  (h D).map (shifted v)=C (qqd v (D.gj 2))*X^4+C (qqd v (D.gj 1))*X^2+C (qqd v (D.gj 0)):=by
  rw[N47.h,ugW.h0]
  simp only[Polynomial.map_add,Polynomial.map_mul,map_C,Polynomial.map_pow,map_X,qqd,
   RingHom.comp_apply]
theorem FxF (j:I) (ord:OrdinaryOrder (sh D j) 4):utl D j:=by
 let v:=x j
 let z:=y D j
 let c:=D.gj 2*C (D.y j)^4+D.gj 1*C (D.y j)^2+D.gj 0
 have e:qqd v (C (D.y j))=C z:=by
  change taylor _ ((C (D.y j)).map ι)=_
  rw[map_C,taylor_C]
 have q:sh D j=C (qqd v (D.gj 2))*X^4+C (qqd v (D.gj 1))*X^2+C (qqd v c):=by
  rw[sh,uBF2,uBPT]
  simp only[add_comp,mul_comp,pow_comp,X_comp,C_comp]
  change C (qqd v (D.gj 2))*(C (C z)+X)^4+C (qqd v (D.gj 1))*(C (C z)+X)^2+C (qqd v (D.gj 0))=_
  unfold c
  rw[show (C (C z)+X:BiPoly L)^4=C (C z)^4+X^4 from add_pow_char_pow _ _ 2 2,CharTwo.add_sq]
  simp only[_root_.map_add,_root_.map_mul,_root_.map_pow,e]
  ring
 have q2:(sh D j).coeff 2=qqd v (D.gj 1):=by rw[q];simp[coeff_C_mul_X_pow,coeff_C]
 have q0:(sh D j).coeff 0=qqd v c:=by rw[q];simp[coeff_C_mul_X_pow]
 constructor
 ·rw[<-uAmz,<-q2,X_pow_dvd_iff];intro i hi;exact ord i 2 (by omega)
 ·change (X-C (BinaryIRSProfile.domain j))^4∣c
  rw[<-uAmz,<-q0,X_pow_dvd_iff];intro i hi;exact ord i 0 (by omega)
theorem uDd7 (ct:ChartNative47 D) (S:ubh D) (k:∀i,D.k i<=3) (v:L)
  (g:Curve L) (an:g.a≠0) (hp:g.Prim) (rn:resultant g.f g.h 5 4≠0)
  (gf:wpi g.f (shiftBi v (u3w D v) (f D))) (gh:wpi g.h (shiftBi v (u3w D v) (h D))):
  ∃(grid:Bool) (n:ℕ) (o:Bool),Scene.inputs g grid n o/\
     uvq D v=qcz grid n/\allowance grid n<=ur3 D v/\
     (uvq D v=0\/uvq D v=2\/uvq D v=4/\X∣qqd v (D.gj 1))/\
     (0<uvq D v->grid=true/\uvq D v<=n+1):=by
 by_cases e:∃i:I,x i=v
 ·obtain ⟨i,rfl⟩:=e
  have u:u3w D (x i)=y D i:=wfr.extend_apply _ _ _
  rw[u] at gf gh
  rw[show uvq D (x i)=uma D i from wfr.extend_apply _ _ _,
      show ur3 D (x i)=u5u D i from wfr.extend_apply _ _ _]
  obtain ⟨n,a,b,c,l,w⟩:=qCF ct S i (k i) g gf gh
  refine ⟨true,n,decide (i∈off S),⟨an,hp,rn,fun _=>⟨a,b,c⟩⟩,?_⟩
  have top:=a.top
  by_cases lo:D.k i<=1
  ·obtain ⟨m,s,p,q,d⟩:=ct.low i lo
   have nm:n=m:=by
    by_contra h
    rcases lt_or_gt_of_ne h with h|h
    ·exact a.ex.elim (fun e=>e ((gf.ord (by omega:n+1<=8)).mpr fun i j ij=>p i j (by omega)))
       (fun e=>e ((gh.ord (by omega:n+1<=8)).mpr fun i j ij=>q i j (by omega)))
    exact d.elim (fun e=>e ((gf.ord (by omega:m+1<=8)).mp fun i j ij=>a.pf i j (by omega)))
     (fun e=>e ((gh.ord (by omega:m+1<=8)).mp fun i j ij=>a.ph i j (by omega)))
   simp only[uma,u5u,qcz,allowance];split_ifs<;>simp_all<;>omega
  have nz:=w (by omega)
  have dv:X∣qqd (x i) (D.gj 1):=by
   rw[<-pow_one (X:L[X]),uAmz]
   exact (pow_dvd_pow _ (by omega:1<=2*D.k i-3)).trans (ujA.ul2 (D:=D) i)
  have eq:uma D i=4:=by unfold uma;split_ifs <;>omega
  rw[eq]
  refine ⟨by simp[qcz,show n≠0 by omega,show ¬n<=2 by omega],?_,.inr (.inr ⟨rfl,dv⟩),fun _=>⟨rfl,by omega⟩⟩
  have mark:n>=4->utl D i:=by
   intro a4
   exact FxF i ((gh.ord (by decide:4<=8)).mp fun i j ij=>a.ph i j (by omega))
  have nt:n=5->D.k i=3:=by
   intro h5
   by_contra h
   obtain ⟨_,_,_,_,ex⟩:=ct.two i (by have:=k i;omega)
   subst n
   exact ex.elim (fun h=>h ((gf.ord (by decide:5<=8)).mp a.pf)) (fun h=>h ((gh.ord (by decide:5<=8)).mp a.ph))
  simp only[u5u,allowance]
  split_ifs<;>first |omega| exact False.elim ((by assumption:¬utl D i) (mark (by omega)))
 refine ⟨false,0,false,⟨an,hp,rn,by intro h;contradiction⟩,?_⟩
 simp[uvq,ur3,Function.extend_apply' _ _ _ e,qcz,allowance]
end ugI
end
end ProximityPrize.SubmissionBinaryLower.ucD.uc3
end
end UnitBlendStamp60
end
